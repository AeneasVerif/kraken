/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Cec.Ref.Miter
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.StepMiter
import LeanQbe.T.Examples.Cec.Seq.SubAig
import LeanQbe.T.Examples.Cec.Seq.KInduction
import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Tests & Axiom Audits for `k`-Induction, Invariants & Retiming (`Cec.Seq.KInduction`)

Exercises all core theorems on general-purpose sequential hardware circuits:
1. A 1-step-unprovable retimed pipeline (`retimeBeforeGate pipeCut` vs `retimeAfterGate pipeCut`,
   moving a register across XOR/AND logic), proved `¬ KIndStep ... 1` and proved `TraceEquiv`
   via `2`-induction (`kInduction_implies_traceEquiv`), structural retiming
   (`retimeForward_traceEquiv`, `retimeBackward_traceEquiv`), and constructive `2`-step AIG
   unrolling miters (`aig_kInduction_implies_traceEquiv`).
2. Invariant-strengthened `k`-induction (`kInduction_with_inv` & `aig_kInduction_with_inv`)
   discharging an unreachable-state false counterexample on a sticky-flag pipeline.
3. FSM re-encoding (`binCounter` vs `oneHotCounter`, 2-bit binary vs 4-bit one-hot modulo-4
   counter) proved `TraceEquiv` via `GenSimRel.ofDec` and `genSim_implies_traceEquiv` plus a
   multi-cycle concrete trace witness.
4. Genuinely broken retimed pipeline rejected by `kIndBase_cex_implies_notTraceEquiv_unconstrained`.
5. Kernel `#print axioms` checks (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecSeqKInductionTest

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq

section

private theorem fin1_eq (j : Fin 1) : j = 0 := by
  rcases j with ⟨_ | _, hj⟩
  · rfl
  · omega

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, hi⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_ | _ | _ | _ | _, hi⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

/-- Pack an arbitrary atom valuation `ρ : Nat → Bool` over atoms `1 .. A` into `Fin (2 ^ A)`. -/
private def packAtoms (ρ : Nat → Bool) : (A : Nat) → Fin (2 ^ A)
  | 0 => ⟨0, by decide⟩
  | n + 1 =>
    let tail := packAtoms ρ n
    let bit := if ρ (n + 1) then 1 else 0
    ⟨tail.val * 2 + bit, by
      have ht := tail.isLt
      rw [Nat.pow_succ]
      cases h : ρ (n + 1) <;> simp [bit, h] <;> omega⟩

private def unpackAtom (A : Nat) (mask : Nat) (n : Nat) : Bool :=
  if 1 ≤ n ∧ n ≤ A then Nat.testBit mask (A - n) else false

private theorem unpack_pack_eq (ρ : Nat → Bool) (A n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ A) :
    unpackAtom A (packAtoms ρ A).val n = ρ n := by
  induction A generalizing n with
  | zero => omega
  | succ m ih =>
    have hb : (packAtoms ρ (m + 1)).val =
        (packAtoms ρ m).val * 2 + (if ρ (m + 1) then 1 else 0) := rfl
    have hDiv2 : (packAtoms ρ (m + 1)).val / 2 = (packAtoms ρ m).val := by
      rw [hb]; cases h : ρ (m + 1) <;> simp <;> omega
    have hMod2 : (packAtoms ρ (m + 1)).val % 2 = (if ρ (m + 1) then 1 else 0) := by
      rw [hb]; cases h : ρ (m + 1) <;> simp <;> omega
    dsimp only [unpackAtom]
    simp only [h1, h2, and_self, ↓reduceIte]
    by_cases hn : n = m + 1
    · subst hn
      rw [Nat.sub_self, Nat.testBit_zero]
      simp only [hMod2]
      cases h : ρ (m + 1) <;> simp
    · have hnm : n ≤ m := by omega
      have hSub : m + 1 - n = (m - n) + 1 := by omega
      rw [hSub, Nat.testBit_succ, hDiv2]
      have hih := ih n h1 hnm
      dsimp only [unpackAtom] at hih
      simp only [h1, hnm, and_self, ↓reduceIte] at hih
      exact hih

private def checkMasks (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => f lo
  | d + 1 => checkMasks f lo d && checkMasks f (lo + 2 ^ d) d

private theorem checkMasks_spec (f : Nat → Bool) (lo d : Nat) :
    checkMasks f lo d = true → ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro h x hx1 hx2
    have heq : x = lo := by omega
    subst heq; exact h
  | succ d ih =>
    intro h x hx1 hx2
    simp only [checkMasks, Bool.and_eq_true] at h
    by_cases hHalf : x < lo + 2 ^ d
    · exact ih lo h.1 x hx1 hHalf
    · have hPow : lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d := by
        rw [Nat.pow_succ]; omega
      exact ih (lo + 2 ^ d) h.2 x (by omega) (by rw [← hPow]; exact hx2)

private theorem miterEquiv_of_masks {m : CecMiter}
    (hAll : checkMasks (fun mask =>
      let vals := m.orig.evalNodes (unpackAtom m.orig.A mask)
      m.outs.all (fun p =>
        Aig.evalLitIn vals p.1 == Aig.evalLitIn vals p.2)) 0 m.orig.A = true) :
    MiterEquiv m := by
  intro ρ q hq
  have hMask := checkMasks_spec _ 0 m.orig.A hAll (packAtoms ρ m.orig.A).val
    (Nat.zero_le _) (by simp [(packAtoms ρ m.orig.A).isLt])
  rw [List.all_eq_true] at hMask
  have hEq : m.orig.evalLit (unpackAtom m.orig.A (packAtoms ρ m.orig.A).val) q.1 =
      m.orig.evalLit (unpackAtom m.orig.A (packAtoms ρ m.orig.A).val) q.2 := by
    exact beq_iff_eq.mp (hMask q hq)
  have hc1 : m.orig.evalLit ρ q.1 =
      m.orig.evalLit (unpackAtom m.orig.A (packAtoms ρ m.orig.A).val) q.1 := by
    apply evalLit_congr_atoms
    intro n h1 h2
    exact (unpack_pack_eq ρ m.orig.A n h1 h2).symm
  have hc2 : m.orig.evalLit ρ q.2 =
      m.orig.evalLit (unpackAtom m.orig.A (packAtoms ρ m.orig.A).val) q.2 := by
    apply evalLit_congr_atoms
    intro n h1 h2
    exact (unpack_pack_eq ρ m.orig.A n h1 h2).symm
  rw [hc1, hc2, hEq]

private theorem checkMasks_add1 (p : Nat → Bool) (lo d : Nat)
    (h0 : checkMasks p lo d = true) (h1 : checkMasks p (lo + 2 ^ d) d = true) :
    checkMasks p lo (d + 1) = true := by
  simp [checkMasks, h0, h1]

/-! ## 1. 1-Step-Unprovable Retimed Pipeline (2-Induction & Structural Retiming) -/

/-- Pipeline cut moving registers across an XOR gate followed by an AND downstream stage:
- Pre-gate flops (`2`): `(p0, p1)` where `p0 := inp 0` and `p1 := rest 0`.
- Combinational cut `gate`: XOR of `(p0, p1)`.
- Downstream flop (`1`): `rest' := gate && inp 0`, output `out := rest`.
Because `p0, p1` vs post-gate flop `q0` are hidden behind `rest` on cycle 0, `1`-induction
fails while `2`-induction and `retimeForward_traceEquiv` both succeed. -/
abbrev pipeCut : RetimeGateCut where
  nIn := 1
  nOut := 1
  nPre := 2
  nGate := 1
  nRest := 1
  gate := fun p _ => p 0 ^^ p 1
  initPreOk := fun p => p = Bits.zero 2
  initGateOk := fun g => g = Bits.zero 1
  initRestOk := fun r => r = Bits.zero 1
  nextPre := fun inp _g r i => if i.val = 0 then inp 0 else r 0
  nextRest := fun inp g _r _ => g 0 && inp 0
  outFn := fun _inp _g r => r

abbrev pipeBefore : SeqCircuit := retimeBeforeGate pipeCut
abbrev pipeAfter : SeqCircuit := retimeAfterGate pipeCut
abbrev pipeInitRel (sG : Bits 3) (sI : Bits 2) : Prop :=
  sG = Bits.zero 3 ∧ sI = Bits.zero 2

/-- Negative witness: `pipeBefore` vs `pipeAfter` is NOT `1`-inductive (`¬ KIndStep ... 1`). -/
theorem pipe_not_1Inductive : ¬ KIndStep pipeBefore pipeAfter rfl rfl 1 := by
  intro hStep
  let sG : Bits 3 := Bits.zero 3
  let sI : Bits 2 := fun i => if i.val = 0 then true else false
  let inps : Fin 2 → Bits 1 := fun _ _ => true
  have hPrev : ∀ t : Fin 1,
      Bits.cast rfl (runTrace pipeAfter sI (fun j => Bits.cast rfl (padInputs inps j))
        t.val).2 =
      (runTrace pipeBefore sG (padInputs inps) t.val).2 ∧ True := by
    intro t
    have ht : t = 0 := fin1_eq t
    subst ht
    refine ⟨?_, trivial⟩
    funext j; have hj : j = ⟨0, by decide⟩ := fin1_eq j; subst hj; rfl
  have h1 := (hStep sG sI inps (fun _ => trivial) (fun _ => trivial) hPrev).1
  have h10 := congrFun h1 ⟨0, by decide⟩
  have hFalse : true = false := by
    simp [runTrace, pipeBefore, pipeAfter, retimeBeforeGate, retimeAfterGate,
      pipeCut, stateAt, padInputs, splitL, splitR, Bits.zero, sG, sI, inps] at h10
  exact Bool.noConfusion hFalse

/-- Direct 2-induction base obligation on `(pipeBefore, pipeAfter)`. -/
theorem pipe_kInd2_base : KIndBase pipeBefore pipeAfter rfl rfl pipeInitRel 2 := by
  intro sG0 sI0 inps _ _ hR0 _ _ t
  rcases hR0 with ⟨rfl, rfl⟩
  refine ⟨?_, trivial⟩
  funext j; have hj : j = ⟨0, by decide⟩ := fin1_eq j; subst hj
  rcases fin2_cases t with ht0 | ht1
  · subst ht0; rfl
  · subst ht1
    simp [runTrace, stateAt, pipeBefore, pipeAfter, retimeBeforeGate, retimeAfterGate,
      pipeCut, splitL, splitR, Bits.zero]

/-- Direct 2-induction step obligation on `(pipeBefore, pipeAfter)`: observing two
consecutive output equalities pins `q0 = r0 ^^ r1` after 1 cycle (when `inp0 = true`)
or pins the downstream AND output to `false` (when `inp0 = false`), closing cycle 2. -/
theorem pipe_kInd2_step : KIndStep pipeBefore pipeAfter rfl rfl 2 := by
  intro sG sI inps _ _ hPrev
  refine ⟨?_, trivial⟩
  have hP0 := congrFun (hPrev ⟨0, by decide⟩).1 ⟨0, by decide⟩
  simp [runTrace, stateAt, padInputs, pipeBefore, pipeAfter,
    retimeBeforeGate, retimeAfterGate, pipeCut, splitR] at hP0
  funext j; have hj : j = ⟨0, by decide⟩ := fin1_eq j; subst hj
  simp [runTrace, stateAt, padInputs, Bits.cast, pipeBefore, pipeAfter,
    retimeBeforeGate, retimeAfterGate, pipeCut, splitL, splitR, joinBits, hP0]

/-- End-to-end 2-induction proof of unbounded `TraceEquiv` for the retimed pipeline. -/
theorem pipe_traceEquiv_via_kInd2 :
    TraceEquiv pipeBefore pipeAfter rfl rfl pipeInitRel :=
  kInduction_implies_traceEquiv (k := 2) (by decide) pipe_kInd2_base pipe_kInd2_step

/-- Structural retiming proof of unbounded `TraceEquiv` for the same pipeline via
`retimeForward_traceEquiv` and `retimeBackward_traceEquiv`. -/
theorem pipe_traceEquiv_via_retiming :
    TraceEquiv pipeBefore pipeAfter rfl rfl pipeInitRel ∧
    TraceEquiv pipeAfter pipeBefore rfl rfl (fun sG sI => pipeInitRel sI sG) := by
  constructor
  · intro sG0 sI0 hIG hII hR0 tr _ hAG hAI t
    apply retimeForward_traceEquiv pipeCut sG0 sI0 hIG hII _ tr hAG hAI t
    rcases hR0 with ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩ <;> funext i <;> rfl
  · intro sG0 sI0 hIG hII hR0 tr _ hAG hAI t
    apply retimeBackward_traceEquiv pipeCut sG0 sI0 hIG hII _ tr hAG hAI t
    rcases hR0 with ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩ <;> funext i <;> rfl

/-- AIG implementation of `pipeBefore` (atoms: `1 = inp0`, `2 = p0`, `3 = p1`, `4 = r`). -/
abbrev pipeBeforeAig : Aig where
  A := 4
  nodes := #[
    -- 0 (node 5, lit 10): p0 && p1  (atoms 2, 3 -> lits 4, 6)
    (4, 6),
    -- 1 (node 6, lit 12): !p0 && !p1 (lits 5, 7)
    (5, 7),
    -- 2 (node 7, lit 14): !10 && !12
    -- Note: !(a && b) && !(!a && !b) = a ^^ b. Let node 7 = (11, 13), so lit 14 = p0 ^^ p1.
    (11, 13),
    -- 3 (node 8, lit 16): (p0 ^^ p1) && inp0 -> lit 16 = nextRest
    (14, 2)
  ]

private theorem pipeBeforeAig_wf : pipeBeforeAig.Wf := by
  intro i
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 => intro hi; have : k + 4 < 4 := hi; omega

private theorem pipeBeforeAig_eval_xor (ρ : Nat → Bool) :
    pipeBeforeAig.evalLit ρ 14 = (ρ 2 ^^ ρ 3) := by
  have ha2 : pipeBeforeAig.evalNode ρ 2 = ρ 2 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha3 : pipeBeforeAig.evalNode ρ 3 = ρ 3 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have hg0 : pipeBeforeAig.evalNode ρ 5 =
      (pipeBeforeAig.evalLit ρ 4 && pipeBeforeAig.evalLit ρ 6) :=
    Aig.evalNode_gate pipeBeforeAig_wf ρ (i := 0) (by decide)
  have hg1 : pipeBeforeAig.evalNode ρ 6 =
      (pipeBeforeAig.evalLit ρ 5 && pipeBeforeAig.evalLit ρ 7) :=
    Aig.evalNode_gate pipeBeforeAig_wf ρ (i := 1) (by decide)
  have hg2 : pipeBeforeAig.evalNode ρ 7 =
      (pipeBeforeAig.evalLit ρ 11 && pipeBeforeAig.evalLit ρ 13) :=
    Aig.evalNode_gate pipeBeforeAig_wf ρ (i := 2) (by decide)
  cases h2 : ρ 2 <;> cases h3 : ρ 3 <;>
    simp [Aig.evalLit, ha2, ha3, hg0, hg1, hg2, h2, h3]

private theorem pipeBeforeAig_eval_nextRest (ρ : Nat → Bool) :
    pipeBeforeAig.evalLit ρ 16 = ((ρ 2 ^^ ρ 3) && ρ 1) := by
  have ha1 : pipeBeforeAig.evalNode ρ 1 = ρ 1 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have hg3 : pipeBeforeAig.evalNode ρ 8 =
      (pipeBeforeAig.evalLit ρ 14 && pipeBeforeAig.evalLit ρ 2) :=
    Aig.evalNode_gate pipeBeforeAig_wf ρ (i := 3) (by decide)
  have h14 := pipeBeforeAig_eval_xor ρ
  rw [Aig.evalLit, show ((16 : UInt32) >>> 1).toNat = 8 from by decide,
      show (((16 : UInt32) &&& 1) != 0) = false from by decide, Bool.xor_false, hg3, h14]
  simp [Aig.evalLit, ha1]

def caPipeBefore : CircuitAig pipeBefore where
  aig := pipeBeforeAig
  wf := pipeBeforeAig_wf
  atoms_ok := rfl
  nextLits := fun i => if i.val = 0 then 2 else if i.val = 1 then 8 else 16
  outLits := fun _ => 8
  assumeLit := 1
  nextLits_wf := fun i => by rcases fin3_cases i with rfl | rfl | rfl <;> decide
  outLits_wf := fun _ => by decide
  assumeLit_wf := by decide
  next_ok := fun inp st i _ => by
    rcases fin3_cases i with rfl | rfl | rfl
    · simp [pipeBefore, retimeBeforeGate, pipeCut, joinBits, Aig.evalLit]
      exact Aig.evalNode_atom _ _ (by omega) (by decide)
    · simp [pipeBefore, retimeBeforeGate, pipeCut, joinBits, splitR, Aig.evalLit]
      exact Aig.evalNode_atom _ _ (by omega) (by decide)
    · simp only [Fin.val_two, show (2 : Nat) ≠ 0 from by decide,
        show (2 : Nat) ≠ 1 from by decide, ↓reduceIte]
      rw [pipeBeforeAig_eval_nextRest]
      simp [pipeBefore, retimeBeforeGate, pipeCut, joinBits, splitL, circEnv]
  out_ok := fun inp st j _ => by
    have hj : j = ⟨0, by decide⟩ := fin1_eq j; subst hj
    simp [pipeBefore, retimeBeforeGate, pipeCut, splitR, Aig.evalLit]
    exact Aig.evalNode_atom _ _ (by omega) (by decide)
  assume_ok := fun _ _ => by rw [Aig.evalLit_one]; simp [pipeBefore, retimeBeforeGate, pipeCut]

/-- AIG implementation of `pipeAfter` (atoms: `1 = inp0`, `2 = q0`, `3 = q1`). -/
abbrev pipeAfterAig : Aig where
  A := 3
  nodes := #[
    -- 0 (node 4, lit 8): inp0 && q1
    (2, 6),
    -- 1 (node 5, lit 10): !inp0 && !q1
    (3, 7),
    -- 2 (node 6, lit 12): inp0 ^^ q1 = q0'
    (9, 11),
    -- 3 (node 7, lit 14): q0 && inp0 = q1'
    (4, 2)
  ]

private theorem pipeAfterAig_wf : pipeAfterAig.Wf := by
  intro i
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 => intro hi; have : k + 4 < 4 := hi; omega

private theorem pipeAfterAig_eval_xor (ρ : Nat → Bool) :
    pipeAfterAig.evalLit ρ 12 = (ρ 1 ^^ ρ 3) := by
  have ha1 : pipeAfterAig.evalNode ρ 1 = ρ 1 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha3 : pipeAfterAig.evalNode ρ 3 = ρ 3 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have hg0 : pipeAfterAig.evalNode ρ 4 = (pipeAfterAig.evalLit ρ 2 && pipeAfterAig.evalLit ρ 6) :=
    Aig.evalNode_gate pipeAfterAig_wf ρ (i := 0) (by decide)
  have hg1 : pipeAfterAig.evalNode ρ 5 = (pipeAfterAig.evalLit ρ 3 && pipeAfterAig.evalLit ρ 7) :=
    Aig.evalNode_gate pipeAfterAig_wf ρ (i := 1) (by decide)
  have hg2 : pipeAfterAig.evalNode ρ 6 = (pipeAfterAig.evalLit ρ 9 && pipeAfterAig.evalLit ρ 11) :=
    Aig.evalNode_gate pipeAfterAig_wf ρ (i := 2) (by decide)
  cases h1 : ρ 1 <;> cases h3 : ρ 3 <;>
    simp [Aig.evalLit, ha1, ha3, hg0, hg1, hg2, h1, h3]

private theorem pipeAfterAig_eval_next1 (ρ : Nat → Bool) :
    pipeAfterAig.evalLit ρ 14 = (ρ 2 && ρ 1) := by
  have ha1 : pipeAfterAig.evalNode ρ 1 = ρ 1 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha2 : pipeAfterAig.evalNode ρ 2 = ρ 2 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have hg3 : pipeAfterAig.evalNode ρ 7 = (pipeAfterAig.evalLit ρ 4 && pipeAfterAig.evalLit ρ 2) :=
    Aig.evalNode_gate pipeAfterAig_wf ρ (i := 3) (by decide)
  rw [Aig.evalLit, show ((14 : UInt32) >>> 1).toNat = 7 from by decide,
      show (((14 : UInt32) &&& 1) != 0) = false from by decide, Bool.xor_false, hg3]
  simp [Aig.evalLit, ha1, ha2]

def caPipeAfter : CircuitAig pipeAfter where
  aig := pipeAfterAig
  wf := pipeAfterAig_wf
  atoms_ok := rfl
  nextLits := fun i => if i.val = 0 then 12 else 14
  outLits := fun _ => 6
  assumeLit := 1
  nextLits_wf := fun i => by rcases fin2_cases i with rfl | rfl <;> decide
  outLits_wf := fun _ => by decide
  assumeLit_wf := by decide
  next_ok := fun inp st i _ => by
    rcases fin2_cases i with rfl | rfl
    · simp only [Fin.val_zero, ↓reduceIte]
      rw [pipeAfterAig_eval_xor]
      simp [pipeAfter, retimeAfterGate, pipeCut, joinBits, splitR, circEnv]
    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
      rw [pipeAfterAig_eval_next1]
      simp [pipeAfter, retimeAfterGate, pipeCut, joinBits, splitL, circEnv]
  out_ok := fun inp st j _ => by
    have hj : j = ⟨0, by decide⟩ := fin1_eq j; subst hj
    simp [pipeAfter, retimeAfterGate, pipeCut, splitR, Aig.evalLit]
    exact Aig.evalNode_atom _ _ (by omega) (by decide)
  assume_ok := fun _ _ => by rw [Aig.evalLit_one]; simp [pipeAfter, retimeAfterGate, pipeCut]

/-- State relation AIG asserting all 5 registers (`3` gold + `2` impl) are `false`. -/
abbrev pipeInitAigRaw : Aig where
  A := 5
  nodes := #[
    -- 0 (node 6, lit 12): !sG0 && !sG1 (lits 3, 5)
    (3, 5),
    -- 1 (node 7, lit 14): !sG2 && !sI0 (lits 7, 9)
    (7, 9),
    -- 2 (node 8, lit 16): (node 6) && (node 7) (lits 12, 14)
    (12, 14),
    -- 3 (node 9, lit 18): (node 8) && !sI1 (lits 16, 11)
    (16, 11)
  ]

private theorem pipeInitAigRaw_wf : pipeInitAigRaw.Wf := by
  intro i
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 => intro hi; have : k + 4 < 4 := hi; omega

private theorem pipeInitAigRaw_eval (ρ : Nat → Bool) :
    pipeInitAigRaw.evalLit ρ 18 =
      (!(ρ 1) && !(ρ 2) && !(ρ 3) && !(ρ 4) && !(ρ 5)) := by
  have ha1 : pipeInitAigRaw.evalNode ρ 1 = ρ 1 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha2 : pipeInitAigRaw.evalNode ρ 2 = ρ 2 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha3 : pipeInitAigRaw.evalNode ρ 3 = ρ 3 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha4 : pipeInitAigRaw.evalNode ρ 4 = ρ 4 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha5 : pipeInitAigRaw.evalNode ρ 5 = ρ 5 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have hg0 : pipeInitAigRaw.evalNode ρ 6 =
      (pipeInitAigRaw.evalLit ρ 3 && pipeInitAigRaw.evalLit ρ 5) :=
    Aig.evalNode_gate pipeInitAigRaw_wf ρ (i := 0) (by decide)
  have hg1 : pipeInitAigRaw.evalNode ρ 7 =
      (pipeInitAigRaw.evalLit ρ 7 && pipeInitAigRaw.evalLit ρ 9) :=
    Aig.evalNode_gate pipeInitAigRaw_wf ρ (i := 1) (by decide)
  have hg2 : pipeInitAigRaw.evalNode ρ 8 =
      (pipeInitAigRaw.evalLit ρ 12 && pipeInitAigRaw.evalLit ρ 14) :=
    Aig.evalNode_gate pipeInitAigRaw_wf ρ (i := 2) (by decide)
  have hg3 : pipeInitAigRaw.evalNode ρ 9 =
      (pipeInitAigRaw.evalLit ρ 16 && pipeInitAigRaw.evalLit ρ 11) :=
    Aig.evalNode_gate pipeInitAigRaw_wf ρ (i := 3) (by decide)
  cases h1 : ρ 1 <;> cases h2 : ρ 2 <;> cases h3 : ρ 3 <;>
    cases h4 : ρ 4 <;> cases h5 : ρ 5 <;>
    simp [Aig.evalLit, ha1, ha2, ha3, ha4, ha5, hg0, hg1, hg2, hg3, h1, h2, h3, h4, h5]

def initPipeAig :
    StateRelAig pipeBefore pipeAfter
      (fun sG sI => pipeBefore.initOk sG ∧ pipeAfter.initOk sI ∧ pipeInitRel sG sI) where
  aig := pipeInitAigRaw
  wf := pipeInitAigRaw_wf
  atoms_ok := rfl
  relLit := 18
  relLit_wf := by decide
  rel_ok := fun sG sI => by
    have hEval : pipeInitAigRaw.evalLit (pairRegEnv sG sI) 18 =
        (!(sG ⟨0, by decide⟩) && !(sG ⟨1, by decide⟩) && !(sG ⟨2, by decide⟩) &&
          !(sI ⟨0, by decide⟩) && !(sI ⟨1, by decide⟩)) := by
      rw [pipeInitAigRaw_eval]; rfl
    rw [hEval]
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    dsimp only [pipeBefore, pipeAfter, retimeBeforeGate, retimeAfterGate, pipeCut, pipeInitRel]
    constructor
    · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
      have hG : sG = Bits.zero 3 := by
        funext i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
      have hI : sI = Bits.zero 2 := by
        funext i; rcases fin2_cases i with rfl | rfl <;> assumption
      subst hG; subst hI
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl, rfl⟩ <;> funext i <;>
        first
        | (rcases fin2_cases i with rfl | rfl; rfl; rfl)
        | (have := fin1_eq i; subst this; rfl)
    · rintro ⟨_, _, rfl, rfl⟩
      decide

private abbrev pipeBase2Norm : CecMiter :=
  ⟨{ A := 7, nodes := #[
      (3, 5), (7, 9), (16, 18), (20, 11), (2, 4), (3, 5), (25, 27), (28, 12),
      (12, 10), (13, 11), (33, 35), (8, 12), (1, 1), (22, 40), (12, 6), (13, 7),
      (45, 47), (48, 14), (14, 38), (15, 39), (53, 55), (36, 14), (1, 1), (42, 60),
      (62, 6), (62, 10), (62, 30), (62, 38)] },
    [(64, 66), (68, 70)]⟩

private abbrev pipeStep2Norm : CecMiter :=
  ⟨{ A := 8, nodes := #[
      (2, 4), (3, 5), (19, 21), (22, 12), (12, 10), (13, 11), (27, 29), (8, 12),
      (1, 1), (1, 34), (6, 10), (7, 11), (39, 41), (36, 43), (12, 6), (13, 7),
      (47, 49), (50, 14), (14, 32), (15, 33), (55, 57), (30, 14), (1, 1), (44, 62),
      (24, 32), (25, 33), (67, 69), (64, 71), (14, 24), (15, 25), (75, 77), (78, 16),
      (16, 60), (17, 61), (83, 85), (58, 16), (1, 1), (72, 90), (92, 52), (92, 60)] },
    [(94, 96)]⟩

theorem pipe_base2_miterEquiv :
    MiterEquiv (unrollKBaseMiter caPipeBefore caPipeAfter rfl rfl initPipeAig 2) := by
  have hEq : unrollKBaseMiter caPipeBefore caPipeAfter rfl rfl initPipeAig 2 = pipeBase2Norm :=
    rfl
  rw [hEq]
  refine miterEquiv_of_masks (checkMasks_add1 _ 0 6 (by decide) (by decide))

private def step2Check (lo d : Nat) : Bool :=
  checkMasks (fun mask =>
    let vals := pipeStep2Norm.orig.evalNodes (unpackAtom pipeStep2Norm.orig.A mask)
    pipeStep2Norm.outs.all (fun p =>
      Aig.evalLitIn vals p.1 == Aig.evalLitIn vals p.2)) lo d

private theorem pipeStep2_chk0 : step2Check 0 5 = true := by decide
private theorem pipeStep2_chk1 : step2Check 32 5 = true := by decide
private theorem pipeStep2_chk2 : step2Check 64 5 = true := by decide
private theorem pipeStep2_chk3 : step2Check 96 5 = true := by decide
private theorem pipeStep2_chk4 : step2Check 128 5 = true := by decide
private theorem pipeStep2_chk5 : step2Check 160 5 = true := by decide
private theorem pipeStep2_chk6 : step2Check 192 5 = true := by decide
private theorem pipeStep2_chk7 : step2Check 224 5 = true := by decide

theorem pipe_step2_miterEquiv :
    MiterEquiv (unrollKStepMiter caPipeBefore caPipeAfter rfl rfl 2) := by
  have hEq : unrollKStepMiter caPipeBefore caPipeAfter rfl rfl 2 = pipeStep2Norm := rfl
  rw [hEq]
  refine miterEquiv_of_masks (checkMasks_add1 _ 0 7 ?_ ?_)
  · exact checkMasks_add1 _ 0 6
      (checkMasks_add1 _ 0 5 pipeStep2_chk0 pipeStep2_chk1)
      (checkMasks_add1 _ 64 5 pipeStep2_chk2 pipeStep2_chk3)
  · exact checkMasks_add1 _ 128 6
      (checkMasks_add1 _ 128 5 pipeStep2_chk4 pipeStep2_chk5)
      (checkMasks_add1 _ 192 5 pipeStep2_chk6 pipeStep2_chk7)

/-- End-to-end constructive `2`-step AIG miter proof of `TraceEquiv` for the retimed pipeline
via `aig_kInduction_implies_traceEquiv`. -/
theorem pipe_traceEquiv_via_aig2 :
    TraceEquiv pipeBefore pipeAfter rfl rfl pipeInitRel :=
  aig_kInduction_implies_traceEquiv caPipeBefore caPipeAfter rfl rfl initPipeAig
    2 (by decide) (by decide) (by decide) pipe_base2_miterEquiv pipe_step2_miterEquiv

/-! ## 2. Invariant-Strengthened `k`-Induction (`aig_kInduction_with_inv`) -/

/-- Golden sticky-flag circuit (`2` regs: `0 = flag`, `1 = data`; `1` input `d`; `1` out).
Initializes `(false, false)`; preserves `flag' = flag`, `data' = d`, `out = data`. -/
abbrev stickyGold : SeqCircuit where
  nIn := 1
  nOut := 1
  nReg := 2
  initOk := fun s => s 0 = false ∧ s 1 = false
  nextState := fun inp s i => if i.val = 0 then s 0 else inp 0
  outFn := fun _ s _ => s 1

/-- Implementation sticky-flag circuit: if `flag = true`, injects `!(inp 0)` into `data'`.
When `flag = false` (`stickyInv`), matches `stickyGold`; without `stickyInv`, 1-ind fails! -/
abbrev stickyImpl : SeqCircuit where
  nIn := 1
  nOut := 1
  nReg := 2
  initOk := fun s => s 0 = false ∧ s 1 = false
  nextState := fun inp s i => if i.val = 0 then s 0 else s 0 ^^ inp 0
  outFn := fun _ s _ => s 1

abbrev stickyInitRel (sG sI : Bits 2) : Prop := sG 0 = false ∧ sI 0 = false
abbrev stickyInv (sG sI : Bits 2) : Prop := sG 0 = false ∧ sI 0 = false

/-- Unstrengthened `1`-induction fails due to unreachable `flag = true` state. -/
theorem sticky_not_1Inductive : ¬ KIndStep stickyGold stickyImpl rfl rfl 1 := by
  intro hStep
  let sG : Bits 2 := fun _ => false
  let sI : Bits 2 := fun i => if i.val = 0 then true else false
  let inps : Fin 2 → Bits 1 := fun _ _ => false
  have hPrev : ∀ t : Fin 1,
      Bits.cast rfl (runTrace stickyImpl sI (fun j => Bits.cast rfl (padInputs inps j))
        t.val).2 =
      (runTrace stickyGold sG (padInputs inps) t.val).2 ∧ True := by
    intro t; have ht := fin1_eq t; subst ht
    exact ⟨funext fun j => by have hj := fin1_eq j; subst hj; rfl, trivial⟩
  have h1 := congrFun (hStep sG sI inps (fun _ => trivial) (fun _ => trivial) hPrev).1 0
  have hFalse : true = false := by
    simp [runTrace, stickyGold, stickyImpl, stateAt, padInputs, sG, sI, inps] at h1
  exact Bool.noConfusion hFalse

abbrev stickyGoldAig : Aig where
  A := 3
  nodes := #[]

def caStickyGold : CircuitAig stickyGold where
  aig := stickyGoldAig
  wf := fun _ hi => by simp at hi
  atoms_ok := rfl
  nextLits := fun i => if i.val = 0 then 4 else 2
  outLits := fun _ => 6
  assumeLit := 1
  nextLits_wf := fun i => by rcases fin2_cases i with rfl | rfl <;> decide
  outLits_wf := fun _ => by decide
  assumeLit_wf := by decide
  next_ok := fun inp st i _ => by
    rcases fin2_cases i with rfl | rfl
    · simp [stickyGold, Aig.evalLit]
      exact Aig.evalNode_atom stickyGoldAig _ (by omega) (by decide)
    · simp [stickyGold, Aig.evalLit]
      exact Aig.evalNode_atom stickyGoldAig _ (by omega) (by decide)
  out_ok := fun inp st j _ => by
    have hj := fin1_eq j; subst hj
    simp [stickyGold, Aig.evalLit]
    exact Aig.evalNode_atom stickyGoldAig _ (by omega) (by decide)
  assume_ok := fun _ _ => by rw [Aig.evalLit_one]; simp

/-- AIG implementation of `stickyImpl` (`A = 3`: `1 = inp0`, `2 = flag`, `3 = data`). -/
abbrev stickyImplAig : Aig where
  A := 3
  nodes := #[
    -- 0 (node 4, lit 8): flag && inp0 (lits 4, 2)
    (4, 2),
    -- 1 (node 5, lit 10): !flag && !inp0 (lits 5, 3)
    (5, 3),
    -- 2 (node 6, lit 12): flag ^^ inp0
    (9, 11)
  ]

private theorem stickyImplAig_wf : stickyImplAig.Wf := by
  intro i
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 => intro hi; have : k + 3 < 3 := hi; omega

private theorem stickyImplAig_eval_xor (ρ : Nat → Bool) :
    stickyImplAig.evalLit ρ 12 = (ρ 2 ^^ ρ 1) := by
  have ha1 : stickyImplAig.evalNode ρ 1 = ρ 1 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha2 : stickyImplAig.evalNode ρ 2 = ρ 2 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have hg0 : stickyImplAig.evalNode ρ 4 =
      (stickyImplAig.evalLit ρ 4 && stickyImplAig.evalLit ρ 2) :=
    Aig.evalNode_gate stickyImplAig_wf ρ (i := 0) (by decide)
  have hg1 : stickyImplAig.evalNode ρ 5 =
      (stickyImplAig.evalLit ρ 5 && stickyImplAig.evalLit ρ 3) :=
    Aig.evalNode_gate stickyImplAig_wf ρ (i := 1) (by decide)
  have hg2 : stickyImplAig.evalNode ρ 6 =
      (stickyImplAig.evalLit ρ 9 && stickyImplAig.evalLit ρ 11) :=
    Aig.evalNode_gate stickyImplAig_wf ρ (i := 2) (by decide)
  cases h1 : ρ 1 <;> cases h2 : ρ 2 <;>
    simp [Aig.evalLit, ha1, ha2, hg0, hg1, hg2, h1, h2]

def caStickyImpl : CircuitAig stickyImpl where
  aig := stickyImplAig
  wf := stickyImplAig_wf
  atoms_ok := rfl
  nextLits := fun i => if i.val = 0 then 4 else 12
  outLits := fun _ => 6
  assumeLit := 1
  nextLits_wf := fun i => by rcases fin2_cases i with rfl | rfl <;> decide
  outLits_wf := fun _ => by decide
  assumeLit_wf := by decide
  next_ok := fun inp st i _ => by
    rcases fin2_cases i with rfl | rfl
    · simp [stickyImpl, Aig.evalLit]
      exact Aig.evalNode_atom _ _ (by omega) (by decide)
    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
      rw [stickyImplAig_eval_xor]; simp [stickyImpl, circEnv]
  out_ok := fun inp st j _ => by
    have hj := fin1_eq j; subst hj
    simp [stickyImpl, Aig.evalLit]
    exact Aig.evalNode_atom _ _ (by omega) (by decide)
  assume_ok := fun _ _ => by rw [Aig.evalLit_one]; simp

/-- Shared AIG for `stickyInv` (`!sG0 && !sI0`, atoms `1..4` = `sG0, sG1, sI0, sI1`). -/
abbrev stickyInvAigRaw : Aig where
  A := 4
  nodes := #[(3, 7)]

private theorem stickyInvAigRaw_wf : stickyInvAigRaw.Wf := by
  intro i
  match i with
  | 0 => decide
  | k + 1 => intro hi; have : k + 1 < 1 := hi; omega

private theorem stickyInvAigRaw_eval (ρ : Nat → Bool) :
    stickyInvAigRaw.evalLit ρ 10 = (!(ρ 1) && !(ρ 3)) := by
  have ha1 : stickyInvAigRaw.evalNode ρ 1 = ρ 1 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha3 : stickyInvAigRaw.evalNode ρ 3 = ρ 3 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have hg0 : stickyInvAigRaw.evalNode ρ 5 =
      (stickyInvAigRaw.evalLit ρ 3 && stickyInvAigRaw.evalLit ρ 7) :=
    Aig.evalNode_gate stickyInvAigRaw_wf ρ (i := 0) (by decide)
  rw [Aig.evalLit, show ((10 : UInt32) >>> 1).toNat = 5 from by decide,
      show (((10 : UInt32) &&& 1) != 0) = false from by decide, Bool.xor_false, hg0]
  simp [Aig.evalLit, ha1, ha3]

def stickyInvAig : StateRelAig stickyGold stickyImpl stickyInv where
  aig := stickyInvAigRaw
  wf := stickyInvAigRaw_wf
  atoms_ok := rfl
  relLit := 10
  relLit_wf := by decide
  rel_ok := fun sG sI => by
    rw [stickyInvAigRaw_eval]
    simp [pairRegEnv, stickyInv]

abbrev stickyInitAigRaw : Aig where
  A := 4
  nodes := #[
    (3, 5),
    (7, 9),
    (10, 12)
  ]

private theorem stickyInitAigRaw_wf : stickyInitAigRaw.Wf := by
  intro i
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 => intro hi; have : k + 3 < 3 := hi; omega

private theorem stickyInitAigRaw_eval (ρ : Nat → Bool) :
    stickyInitAigRaw.evalLit ρ 14 = (!(ρ 1) && !(ρ 2) && !(ρ 3) && !(ρ 4)) := by
  have ha1 : stickyInitAigRaw.evalNode ρ 1 = ρ 1 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha2 : stickyInitAigRaw.evalNode ρ 2 = ρ 2 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha3 : stickyInitAigRaw.evalNode ρ 3 = ρ 3 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha4 : stickyInitAigRaw.evalNode ρ 4 = ρ 4 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have hg0 : stickyInitAigRaw.evalNode ρ 5 =
      (stickyInitAigRaw.evalLit ρ 3 && stickyInitAigRaw.evalLit ρ 5) :=
    Aig.evalNode_gate stickyInitAigRaw_wf ρ (i := 0) (by decide)
  have hg1 : stickyInitAigRaw.evalNode ρ 6 =
      (stickyInitAigRaw.evalLit ρ 7 && stickyInitAigRaw.evalLit ρ 9) :=
    Aig.evalNode_gate stickyInitAigRaw_wf ρ (i := 1) (by decide)
  have hg2 : stickyInitAigRaw.evalNode ρ 7 =
      (stickyInitAigRaw.evalLit ρ 10 && stickyInitAigRaw.evalLit ρ 12) :=
    Aig.evalNode_gate stickyInitAigRaw_wf ρ (i := 2) (by decide)
  cases h1 : ρ 1 <;> cases h2 : ρ 2 <;> cases h3 : ρ 3 <;> cases h4 : ρ 4 <;>
    simp [Aig.evalLit, ha1, ha2, ha3, ha4, hg0, hg1, hg2, h1, h2, h3, h4]

def initStickyAig :
    StateRelAig stickyGold stickyImpl
      (fun sG sI => stickyGold.initOk sG ∧ stickyImpl.initOk sI ∧ stickyInitRel sG sI) where
  aig := stickyInitAigRaw
  wf := stickyInitAigRaw_wf
  atoms_ok := rfl
  relLit := 14
  relLit_wf := by decide
  rel_ok := fun sG sI => by
    rw [stickyInitAigRaw_eval]
    simp only [pairRegEnv, stickyGold, stickyImpl, stickyInitRel]
    cases h0 : sG 0 <;> cases h1 : sG 1 <;> cases h2 : sI 0 <;> cases h3 : sI 1 <;>
      simp [h0, h1, h2, h3]

theorem sticky_base1_miterEquiv :
    MiterEquiv (unrollKBaseMiterWithInv caStickyGold caStickyImpl rfl rfl
      initStickyAig stickyInvAig 1) :=
  miterEquiv_of_masks (by decide)

theorem sticky_step1_miterEquiv :
    MiterEquiv (unrollKStepMiterWithInv caStickyGold caStickyImpl rfl rfl stickyInvAig 1) :=
  miterEquiv_of_masks (by decide)

/-- End-to-end invariant-strengthened AIG `1`-induction proof of `TraceEquiv`. -/
theorem sticky_traceEquiv_via_aig :
    TraceEquiv stickyGold stickyImpl rfl rfl stickyInitRel :=
  aig_kInduction_with_inv caStickyGold caStickyImpl rfl rfl initStickyAig stickyInvAig
    1 (by decide) (by decide) (by decide) sticky_base1_miterEquiv sticky_step1_miterEquiv

/-! ## 3. FSM Re-Encoding: 2-Bit Binary vs 4-Bit One-Hot Counter (`GenSimRel.ofDec`) -/

/-- 2-bit binary modulo-4 counter with enable input `en` (`0 = lsb`, `1 = msb`). -/
abbrev binCounter : SeqCircuit where
  nIn := 1
  nOut := 2
  nReg := 2
  initOk := fun s => s 0 = false ∧ s 1 = false
  nextState := fun inp s i =>
    if i.val = 0 then (if inp 0 then !s 0 else s 0)
    else (if inp 0 then (s 1 ^^ s 0) else s 1)
  outFn := fun _ s => s

/-- 4-bit one-hot modulo-4 counter with enable input `en`. -/
abbrev oneHotCounter : SeqCircuit where
  nIn := 1
  nOut := 2
  nReg := 4
  initOk := fun s => s 0 = true ∧ s 1 = false ∧ s 2 = false ∧ s 3 = false
  nextState := fun inp s i =>
    if inp 0 then
      (if i.val = 0 then s 3 else if i.val = 1 then s 0 else if i.val = 2 then s 1 else s 2)
    else s i
  outFn := fun _ s i =>
    if i.val = 0 then (s 1 || s 3) else (s 2 || s 3)

def decOneHot (sI : Bits 4) : Bits 2 :=
  fun i => if i.val = 0 then (sI 1 || sI 3) else (sI 2 || sI 3)

def oneHotInv (sI : Bits 4) : Prop :=
  (sI 0 = true ∧ sI 1 = false ∧ sI 2 = false ∧ sI 3 = false) ∨
  (sI 0 = false ∧ sI 1 = true ∧ sI 2 = false ∧ sI 3 = false) ∨
  (sI 0 = false ∧ sI 1 = false ∧ sI 2 = true ∧ sI 3 = false) ∨
  (sI 0 = false ∧ sI 1 = false ∧ sI 2 = false ∧ sI 3 = true)

def counterGenSim : GenSimRel binCounter oneHotCounter rfl rfl :=
  GenSimRel.ofDec decOneHot oneHotInv
    (fun _ sI _ hII _ => Or.inl hII)
    (fun inp sI _ _ hInv => by
      refine ⟨?_, ?_, ?_⟩
      · funext j; rcases fin2_cases j with rfl | rfl <;> rfl
      · funext j
        rcases fin2_cases j with rfl | rfl <;>
          rcases hInv with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
            ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
          cases he : inp 0 <;>
          simp [decOneHot, oneHotCounter, binCounter, h0, h1, h2, h3, he] <;> decide
      · rcases hInv with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
            ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
          cases he : inp 0 <;>
          simp [oneHotInv, oneHotCounter, h0, h1, h2, h3, he] <;> decide)

/-- Unbounded `TraceEquiv` between binary and one-hot FSMs via `genSim_implies_traceEquiv`. -/
theorem counter_reencoding_traceEquiv :
    TraceEquiv binCounter oneHotCounter rfl rfl (fun sG sI => sG = decOneHot sI) :=
  genSim_implies_traceEquiv counterGenSim

/-- Concrete 8-cycle non-vacuity trace verifying identical modulo-4 outputs with stall cycles. -/
theorem counter_nonvacuous_trace :
    let sG0 : Bits 2 := fun _ => false
    let sI0 : Bits 4 := fun i => i.val == 0
    let tr : Nat → Bits 1 := fun t _ => t % 3 != 1
    (List.range 8).map (fun t =>
      ( (runTrace binCounter sG0 tr t).2 0, (runTrace binCounter sG0 tr t).2 1 )) =
    (List.range 8).map (fun t =>
      ( (runTrace oneHotCounter sI0 tr t).2 0, (runTrace oneHotCounter sI0 tr t).2 1 )) := by
  decide

/-! ## 4. Broken Retimed Pipeline Rejected by `kIndBase_cex_implies_notTraceEquiv` -/

/-- Broken retimed circuit: `gate` register uses `OR` (`||`) instead of `AND` (`&&`)
in downstream `q1' = q0 || inp0`, diverging whenever `(q0, inp0) = (false, true)`. -/
abbrev brokenPipeAfter : SeqCircuit where
  nIn := 1
  nOut := 1
  nReg := 2
  initOk := fun s => s = Bits.zero 2
  nextState := fun inp s i =>
    if i.val = 0 then (inp 0 ^^ s 1) else (s 0 || inp 0)
  outFn := fun _ s => fun _ => s 1

abbrev brokenPipeAig : Aig where
  A := 3
  nodes := #[
    -- 0 (node 4, lit 8): inp0 && q1
    (2, 6),
    -- 1 (node 5, lit 10): !inp0 && !q1
    (3, 7),
    -- 2 (node 6, lit 12): inp0 ^^ q1
    (9, 11),
    -- 3 (node 7, lit 14): !q0 && !inp0 -> lit 15 = q0 || inp0
    (5, 3)
  ]

private theorem brokenPipeAig_wf : brokenPipeAig.Wf := by
  intro i
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 => intro hi; have : k + 4 < 4 := hi; omega

private theorem brokenPipeAig_eval_xor (ρ : Nat → Bool) :
    brokenPipeAig.evalLit ρ 12 = (ρ 1 ^^ ρ 3) := by
  have ha1 : brokenPipeAig.evalNode ρ 1 = ρ 1 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha3 : brokenPipeAig.evalNode ρ 3 = ρ 3 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have hg0 : brokenPipeAig.evalNode ρ 4 =
      (brokenPipeAig.evalLit ρ 2 && brokenPipeAig.evalLit ρ 6) :=
    Aig.evalNode_gate brokenPipeAig_wf ρ (i := 0) (by decide)
  have hg1 : brokenPipeAig.evalNode ρ 5 =
      (brokenPipeAig.evalLit ρ 3 && brokenPipeAig.evalLit ρ 7) :=
    Aig.evalNode_gate brokenPipeAig_wf ρ (i := 1) (by decide)
  have hg2 : brokenPipeAig.evalNode ρ 6 =
      (brokenPipeAig.evalLit ρ 9 && brokenPipeAig.evalLit ρ 11) :=
    Aig.evalNode_gate brokenPipeAig_wf ρ (i := 2) (by decide)
  cases h1 : ρ 1 <;> cases h3 : ρ 3 <;>
    simp [Aig.evalLit, ha1, ha3, hg0, hg1, hg2, h1, h3]

private theorem brokenPipeAig_eval_or (ρ : Nat → Bool) :
    brokenPipeAig.evalLit ρ 15 = (ρ 2 || ρ 1) := by
  have ha1 : brokenPipeAig.evalNode ρ 1 = ρ 1 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have ha2 : brokenPipeAig.evalNode ρ 2 = ρ 2 := Aig.evalNode_atom _ _ (by omega) (by decide)
  have hg3 : brokenPipeAig.evalNode ρ 7 =
      (brokenPipeAig.evalLit ρ 5 && brokenPipeAig.evalLit ρ 3) :=
    Aig.evalNode_gate brokenPipeAig_wf ρ (i := 3) (by decide)
  rw [Aig.evalLit, show ((15 : UInt32) >>> 1).toNat = 7 from by decide,
      show (((15 : UInt32) &&& 1) != 0) = true from by decide, Bool.xor_true, hg3]
  cases h1 : ρ 1 <;> cases h2 : ρ 2 <;> simp [Aig.evalLit, ha1, ha2, h1, h2]

def caBrokenPipe : CircuitAig brokenPipeAfter where
  aig := brokenPipeAig
  wf := brokenPipeAig_wf
  atoms_ok := rfl
  nextLits := fun i => if i.val = 0 then 12 else 15
  outLits := fun _ => 6
  assumeLit := 1
  nextLits_wf := fun i => by rcases fin2_cases i with rfl | rfl <;> decide
  outLits_wf := fun _ => by decide
  assumeLit_wf := by decide
  next_ok := fun inp st i _ => by
    rcases fin2_cases i with rfl | rfl
    · simp only [Fin.val_zero, ↓reduceIte]
      rw [brokenPipeAig_eval_xor]; simp [brokenPipeAfter, circEnv]
    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
      rw [brokenPipeAig_eval_or]; simp [brokenPipeAfter, circEnv]
  out_ok := fun inp st j _ => by
    have hj := fin1_eq j; subst hj
    simp [brokenPipeAfter, Aig.evalLit]
    exact Aig.evalNode_atom _ _ (by omega) (by decide)
  assume_ok := fun _ _ => by rw [Aig.evalLit_one]; simp

def initBrokenPipeAig :
    StateRelAig pipeBefore brokenPipeAfter
      (fun sG sI => pipeBefore.initOk sG ∧ brokenPipeAfter.initOk sI ∧ pipeInitRel sG sI) where
  aig := pipeInitAigRaw
  wf := pipeInitAigRaw_wf
  atoms_ok := rfl
  relLit := 18
  relLit_wf := by decide
  rel_ok := fun sG sI => by
    have hEval : pipeInitAigRaw.evalLit (pairRegEnv sG sI) 18 =
        (!(sG ⟨0, by decide⟩) && !(sG ⟨1, by decide⟩) && !(sG ⟨2, by decide⟩) &&
          !(sI ⟨0, by decide⟩) && !(sI ⟨1, by decide⟩)) := by
      rw [pipeInitAigRaw_eval]; rfl
    rw [hEval]
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    dsimp only [pipeBefore, brokenPipeAfter, retimeBeforeGate, pipeCut, pipeInitRel]
    constructor
    · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
      have hG : sG = Bits.zero 3 := by
        funext i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
      have hI : sI = Bits.zero 2 := by
        funext i; rcases fin2_cases i with rfl | rfl <;> assumption
      subst hG; subst hI
      refine ⟨⟨?_, ?_⟩, rfl, rfl, rfl⟩ <;> funext i <;>
        first
        | (rcases fin2_cases i with rfl | rfl; rfl; rfl)
        | (have := fin1_eq i; subst this; rfl)
    · rintro ⟨_, _, rfl, rfl⟩
      decide

/-- Concrete counterexample assignment: initial states all `false`, `inp0 = true` (atom 6). -/
private def brokenCexEnv (n : Nat) : Bool := n == 6

private theorem brokenPipe_cex_check :
    let m := unrollKBaseMiter caPipeBefore caBrokenPipe rfl rfl initBrokenPipeAig 2
    ∃ q ∈ m.outs, m.orig.evalLit brokenCexEnv q.1 ≠ m.orig.evalLit brokenCexEnv q.2 := by
  decide

theorem brokenPipe_miter_nonEquiv :
    MiterNonEquiv (unrollKBaseMiter caPipeBefore caBrokenPipe rfl rfl initBrokenPipeAig 2) :=
  ⟨brokenCexEnv, brokenPipe_cex_check⟩

/-- Broken retimed circuit rejected with `¬ TraceEquiv` via `kIndBase_cex_implies_notTraceEquiv`. -/
theorem brokenPipe_not_traceEquiv :
    ¬ TraceEquiv pipeBefore brokenPipeAfter rfl rfl pipeInitRel :=
  kIndBase_cex_implies_notTraceEquiv_unconstrained caPipeBefore caBrokenPipe rfl rfl
    (fun _ _ => trivial) (fun _ _ => trivial) initBrokenPipeAig 2 (by decide)
    brokenPipe_miter_nonEquiv

/-! ## 5. Kernel `#print axioms` Checks (`<= std3`) -/

#assert_std3 kInduction_implies_traceEquiv
#assert_std3 kInduction_with_inv
#assert_std3 genSim_implies_traceEquiv
#assert_std3 retimeForward_traceEquiv
#assert_std3 retimeBackward_traceEquiv
#assert_std3 aig_kInduction_implies_traceEquiv
#assert_std3 aig_kInduction_with_inv
#assert_std3 kIndBase_cex_implies_notTraceEquiv
#assert_std3 pipe_not_1Inductive
#assert_std3 pipe_traceEquiv_via_kInd2
#assert_std3 pipe_traceEquiv_via_retiming
set_option maxHeartbeats 400000 in
#assert_std3 pipe_traceEquiv_via_aig2
#assert_std3 sticky_not_1Inductive
#assert_std3 sticky_traceEquiv_via_aig
#assert_std3 counter_reencoding_traceEquiv
#assert_std3 brokenPipe_not_traceEquiv

end

end LeanQbeTest.T.CecSeqKInductionTest
