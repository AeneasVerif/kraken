/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.FieldCompose
public import LeanQbe.T.Examples.Cec.Seq.RModule

/-!
# Non-Circular & Circular Assume-Guarantee for `Cec.Seq.RModule` (`Cec.Seq.RModuleAg`)

Proves both classical Alur–Henzinger circular Assume-Guarantee (FMSD 1999, Theorem 2) and
dynamic sibling guarantee-to-assumption discharge for parallel Reactive Modules (`<= std3`,
`0` sorry):
- `PrefixExec`, `PrefixTrace`, `RefinesPrefix`, `TraceClosed`, and `deterministic_traceClosed`.
- `par_circular_ag_prefix` & `par_circular_ag` (Alur–Henzinger Theorem 2):
  `P₁ ‖ Q₂ ⊑ Q₁ ∧ Q₁ ‖ P₂ ⊑ Q₂ → P₁ ‖ P₂ ⊑ Q₁ ‖ Q₂` proved by strong lexicographic induction
  on `(cycle t, sub-round rank r)` using `RModule.causalExtend` and `par_subround_fixpoint`.
- `AssumedRefines`, `par_assume_guarantee` (circular sibling protocol-invariant discharge across
  bidirectional `valid`/`ready` false cycles by strong induction on `(cycle t, rank r)`), and
  `par_noncircular_ag` (one-way producer-guarantee → consumer-assumption discharge).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

namespace RModule

@[expose] public section

/-! ## 1. Finite-Prefix Traces, Sub-Round Traces & `TraceClosed` -/

/-- Finite `T`-cycle execution of `M` (cycles `0 .. T` inclusive). -/
def PrefixExec (M : RModule) (T : Nat) (trIn : Nat → Bits M.nIn)
    (trOut : Nat → Bits M.nOut) (trSt : Nat → M.State) : Prop :=
  M.initOk (trSt 0) ∧ ∀ t ≤ T, M.stepRel (trIn t) (trSt t) (trSt (t + 1)) (trOut t)

/-- Observable finite `T`-cycle prefix trace of `M`. -/
def PrefixTrace (M : RModule) (T : Nat) (trIn : Nat → Bits M.nIn)
    (trOut : Nat → Bits M.nOut) : Prop :=
  ∃ trSt : Nat → M.State, M.PrefixExec T trIn trOut trSt

/-- Prefix-trace refinement `P ⊑_pref Q`: every finite prefix trace of `P` is a prefix trace
of `Q`. -/
def RefinesPrefix (P Q : RModule) (hIn : P.nIn = Q.nIn) (hOut : P.nOut = Q.nOut) : Prop :=
  ∀ (T : Nat) (trIn : Nat → Bits P.nIn) (trOut : Nat → Bits P.nOut),
    P.PrefixTrace T trIn trOut →
    Q.PrefixTrace T (fun t => Bits.cast hIn (trIn t)) (fun t => Bits.cast hOut (trOut t))

/-- A module is `TraceClosed` (safety-closed) if every infinite input-output trace whose finite
prefixes all belong to `M` is an infinite trace of `M`. All deterministic modules with unique
initial state (e.g., reset-initialized `SeqCircuit` and `Quartz` specs) are `TraceClosed`. -/
def TraceClosed (M : RModule) : Prop :=
  ∀ (trIn : Nat → Bits M.nIn) (trOut : Nat → Bits M.nOut),
    (∀ T : Nat, M.PrefixTrace T trIn trOut) → M.ExecTrace trIn trOut

/-- Sub-round prefix trace of `M` up to `(cycle t, rank < r)`: matches `trOut` on all cycles
`k < t` and on all output fields of rank `< r` at cycle `t`. -/
def SubRoundTrace (M : RModule) (rankOf : Fin M.outLayout.fields.size → Nat)
    (t r : Nat) (trIn : Nat → Bits M.nIn) (trOut : Nat → Bits M.nOut) : Prop :=
  ∃ (trSt : Nat → M.State) (outT : Bits M.nOut),
    M.initOk (trSt 0) ∧
    (∀ k < t, M.stepRel (trIn k) (trSt k) (trSt (k + 1)) (trOut k)) ∧
    M.stepRel (trIn t) (trSt t) (trSt (t + 1)) outT ∧
    ∀ g : Fin M.outLayout.fields.size, rankOf g < r →
      AgreeOnField M.outLayout.fields[g] (trOut t) outT

/-- Assumed trace refinement: every valid execution of `P` satisfying `P.assume` at every cycle
produces an observable trace of `Q`. -/
def AssumedRefines (P Q : RModule) (hIn : P.nIn = Q.nIn) (hOut : P.nOut = Q.nOut) : Prop :=
  ∀ (trIn : Nat → Bits P.nIn) (trOut : Nat → Bits P.nOut) (trStP : Nat → P.State),
    P.Exec trIn trOut trStP →
    (∀ t : Nat, P.assume (trIn t) (trStP t)) →
    Q.ExecTrace (fun t => Bits.cast hIn (trIn t)) (fun t => Bits.cast hOut (trOut t))

/-- Same-layout interface witness identifying `P` and `Q`'s port layouts so one `ParWireMap`
can wire either `P` or `Q` identically into a parallel composition. -/
structure SameInterface (P Q : RModule) where
  hIn : P.nIn = Q.nIn
  hOut : P.nOut = Q.nOut
  hInL : hIn ▸ P.inLayout = Q.inLayout
  hOutL : hOut ▸ P.outLayout = Q.outLayout

end

public section

/-! ## 2. Basic `TraceClosed` & Sub-Round Continuation Lemmas -/

/-- Any deterministic `RModule` with a unique initial state is `TraceClosed`. -/
theorem deterministic_traceClosed (M : RModule) (hDet : M.Deterministic)
    (hInitUniq : ∀ s₁ s₂, M.initOk s₁ → M.initOk s₂ → s₁ = s₂) :
    M.TraceClosed := by
  intro trIn trOut hAll
  have h0 := hAll 0
  let stOf : Nat → M.State := fun t => Classical.choose (hAll t) t
  have hSpec : ∀ T, M.PrefixExec T trIn trOut (Classical.choose (hAll T)) :=
    fun T => Classical.choose_spec (hAll T)
  have hAgree : ∀ T₁ T₂ t, t ≤ T₁ → t ≤ T₂ →
      Classical.choose (hAll T₁) t = Classical.choose (hAll T₂) t := by
    intro T₁ T₂ t h1 h2
    induction t with
    | zero => exact hInitUniq _ _ (hSpec T₁).1 (hSpec T₂).1
    | succ k ih =>
      have hk := ih (Nat.le_of_succ_le h1) (Nat.le_of_succ_le h2)
      have hs1 := (hSpec T₁).2 k (Nat.le_of_succ_le h1)
      have hs2 := (hSpec T₂).2 k (Nat.le_of_succ_le h2)
      rw [hk] at hs1
      exact (hDet _ _ _ _ _ _ hs1 hs2).1
  refine ⟨stOf, (hSpec 0).1, fun t => ?_⟩
  have ht1 : stOf t = Classical.choose (hAll (t + 1)) t :=
    hAgree t (t + 1) t (Nat.le_refl t) (Nat.le_succ t)
  rw [ht1]
  exact (hSpec (t + 1)).2 t (Nat.le_succ t)

/-- Extend any finite prefix execution of `A ‖ B` past cycle `t` into a full infinite execution
using `(A ‖ B).receptive`. -/
private theorem extend_par_infinite {A B : RModule} (wm : ParWireMap A B) (ranks : Array Nat)
    (hAcyc : checkFieldAcyclic (parInternalEdges A B wm) ranks = true)
    (extIn : Nat → Bits wm.extNIn) (t : Nat)
    (stAPref : Nat → A.State) (stBPref : Nat → B.State)
    (outAPref : Nat → Bits A.nOut) (outBPref : Nat → Bits B.nOut)
    (hInitA : A.initOk (stAPref 0)) (hInitB : B.initOk (stBPref 0))
    (hSteps : ∀ k ≤ t,
      A.stepRel (wireInP wm (extIn k) (outBPref k)) (stAPref k) (stAPref (k + 1)) (outAPref k) ∧
      B.stepRel (wireInQ wm (extIn k) (outAPref k)) (stBPref k) (stBPref (k + 1)) (outBPref k)) :
    ∃ (stA : Nat → A.State) (stB : Nat → B.State)
      (outA : Nat → Bits A.nOut) (outB : Nat → Bits B.nOut),
      A.initOk (stA 0) ∧ B.initOk (stB 0) ∧
      (∀ k ≤ t, outA k = outAPref k ∧ outB k = outBPref k) ∧
      (∀ k : Nat,
        A.stepRel (wireInP wm (extIn k) (outB k)) (stA k) (stA (k + 1)) (outA k) ∧
        B.stepRel (wireInQ wm (extIn k) (outA k)) (stB k) (stB (k + 1)) (outB k)) := by
  have hStepPar : ∀ (k : Nat) (s : A.State × B.State),
      ∃ r : (A.State × B.State) × Bits A.nOut × Bits B.nOut,
        A.stepRel (wireInP wm (extIn k) r.2.2) s.1 r.1.1 r.2.1 ∧
        B.stepRel (wireInQ wm (extIn k) r.2.1) s.2 r.1.2 r.2.2 := by
    intro k s
    obtain ⟨s', _, outA, outB, hA, hB, _⟩ := (par A B wm ranks hAcyc).receptive (extIn k) s
    exact ⟨(s', outA, outB), hA, hB⟩
  let nextPair : Nat → A.State × B.State → (A.State × B.State) × Bits A.nOut × Bits B.nOut :=
    fun k s => Classical.choose (hStepPar k s)
  let tailSt : Nat → A.State × B.State :=
    Nat.rec (stAPref (t + 1), stBPref (t + 1)) fun d s => (nextPair (t + 1 + d) s).1
  let stA : Nat → A.State := fun k =>
    if k ≤ t + 1 then stAPref k else (tailSt (k - (t + 1))).1
  let stB : Nat → B.State := fun k =>
    if k ≤ t + 1 then stBPref k else (tailSt (k - (t + 1))).2
  let outA : Nat → Bits A.nOut := fun k =>
    if k ≤ t then outAPref k else (nextPair k (tailSt (k - (t + 1)))).2.1
  let outB : Nat → Bits B.nOut := fun k =>
    if k ≤ t then outBPref k else (nextPair k (tailSt (k - (t + 1)))).2.2
  refine ⟨stA, stB, outA, outB, ?_, ?_, ?_, ?_⟩
  · simp [stA, hInitA]
  · simp [stB, hInitB]
  · intro k hk; simp [outA, outB, hk]
  · intro k
    by_cases hk : k ≤ t
    · have hk1 : k ≤ t + 1 := by omega
      have hk2 : k + 1 ≤ t + 1 := by omega
      simp only [stA, stB, outA, outB, hk, hk1, hk2, ↓reduceIte]
      exact hSteps k hk
    · have hgt : t + 1 ≤ k := by omega
      have hNotK : ¬ (k ≤ t) := hk
      have hNotK2 : ¬ (k + 1 ≤ t + 1) := by omega
      have hSub1 : k + 1 - (t + 1) = (k - (t + 1)) + 1 := by omega
      have hAddSub : t + 1 + (k - (t + 1)) = k := by omega
      have hStA : stA k = (tailSt (k - (t + 1))).1 := by
        dsimp only [stA]
        by_cases heq : k = t + 1
        · subst heq; simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self]; rfl
        · have hnot : ¬ (k ≤ t + 1) := by omega
          simp [hnot]
      have hStB : stB k = (tailSt (k - (t + 1))).2 := by
        dsimp only [stB]
        by_cases heq : k = t + 1
        · subst heq; simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self]; rfl
        · have hnot : ¬ (k ≤ t + 1) := by omega
          simp [hnot]
      have hStA' : stA (k + 1) = (nextPair k (tailSt (k - (t + 1)))).1.1 := by
        simp only [stA, hNotK2, ↓reduceIte, hSub1, tailSt, hAddSub]
      have hStB' : stB (k + 1) = (nextPair k (tailSt (k - (t + 1)))).1.2 := by
        simp only [stB, hNotK2, ↓reduceIte, hSub1, tailSt, hAddSub]
      simp only [outA, outB, hNotK, ↓reduceIte, hStA, hStB, hStA', hStB']
      exact Classical.choose_spec (hStepPar k (tailSt (k - (t + 1))))

/-- Core sub-round stitching lemma for Alur–Henzinger Theorem 2:
given a full execution of `A` on `(extIn, outB)` up through cycle `t`, and a `SubRoundTrace`
of `B` up to `(cycle t, rank < r)` on `(extIn, outA)`, constructs a **full infinite execution**
`(extIn, outA', outB')` of `A ‖ B` agreeing with `(outA, outB)` on all cycles `< t`, with `outA`
on all `A`-fields of rank `≤ r` at cycle `t`, and with `outB` on all `B`-fields of rank `< r`
at cycle `t`! -/
private theorem stitch_par_subround {A B : RModule} (wm : ParWireMap A B) (ranks : Array Nat)
    (hAcyc : checkFieldAcyclic (parInternalEdges A B wm) ranks = true)
    (extIn : Nat → Bits wm.extNIn)
    (outA : Nat → Bits A.nOut) (outB : Nat → Bits B.nOut)
    (t r : Nat)
    (stA0 : Nat → A.State)
    (hInitA : A.initOk (stA0 0))
    (hStepsA : ∀ k ≤ t, A.stepRel (wireInP wm (extIn k) (outB k)) (stA0 k) (stA0 (k + 1)) (outA k))
    (hSubB : SubRoundTrace B (fun gB => parNodeRank (P := A) (Q := B) ranks (.inr gB)) t r
      (fun k => wireInQ wm (extIn k) (outA k)) outB) :
    ∃ (stA' : Nat → A.State) (stB' : Nat → B.State)
      (outA' : Nat → Bits A.nOut) (outB' : Nat → Bits B.nOut),
      A.initOk (stA' 0) ∧ B.initOk (stB' 0) ∧
      (∀ k < t, outA' k = outA k ∧ outB' k = outB k) ∧
      (∀ gA : Fin A.outLayout.fields.size,
        parNodeRank (P := A) (Q := B) ranks (.inl gA) ≤ r →
        AgreeOnField A.outLayout.fields[gA] (outA t) (outA' t)) ∧
      (∀ gB : Fin B.outLayout.fields.size,
        parNodeRank (P := A) (Q := B) ranks (.inr gB) < r →
        AgreeOnField B.outLayout.fields[gB] (outB t) (outB' t)) ∧
      (∀ k : Nat,
        A.stepRel (wireInP wm (extIn k) (outB' k)) (stA' k) (stA' (k + 1)) (outA' k) ∧
        B.stepRel (wireInQ wm (extIn k) (outA' k)) (stB' k) (stB' (k + 1)) (outB' k)) := by
  obtain ⟨stB0, outBt, hInitB, hStepsB_lt, hStepBt, hAgBt⟩ := hSubB
  let coneA : Fin A.outLayout.fields.size → Bool := fun gA =>
    decide (parNodeRank (P := A) (Q := B) ranks (.inl gA) ≤ r)
  let coneB : Fin B.outLayout.fields.size → Bool := fun gB =>
    decide (parNodeRank (P := A) (Q := B) ranks (.inr gB) < r)
  have hInitA_t := A.causalExtend coneA
    (wireInP wm (extIn t) (outB t)) (wireInP wm (extIn t) outBt)
    (stA0 t) (stA0 (t + 1)) (outA t) (hStepsA t (Nat.le_refl t))
    (fun gA hCA fA hDep => by
      cases hSrc : wm.inP fA with
      | ext e => exact wireInP_agree_ext wm hSrc (fun _ _ => rfl)
      | peer gB =>
        apply wireInP_agree_peer wm hSrc
        have hLe : parNodeRank (P := A) (Q := B) ranks (.inl gA) ≤ r := of_decide_eq_true hCA
        have hLt := parAcyclic_right_to_left hAcyc hDep hSrc
        exact hAgBt gB (by dsimp only; omega))
  have hInitB_t : ∃ stB' outB',
      B.stepRel (wireInQ wm (extIn t) (outA t)) (stB0 t) stB' outB' ∧
      ∀ gB, coneB gB = true → AgreeOnField B.outLayout.fields[gB] outBt outB' :=
    ⟨stB0 (t + 1), outBt, hStepBt, fun _ _ _ _ => rfl⟩
  obtain ⟨stAt', stBt', outAt', outBt', hSAt, hSBt, hAgAt', hAgBt'⟩ :=
    par_subround_fixpoint A B wm ranks hAcyc (extIn t) (stA0 t) (stB0 t) coneA coneB
      (fun gA fA gB hCA hDep hSrc => by
        have hLe : parNodeRank (P := A) (Q := B) ranks (.inl gA) ≤ r := of_decide_eq_true hCA
        have hLt := parAcyclic_right_to_left hAcyc hDep hSrc
        exact decide_eq_true (by omega))
      (fun gB fB gA hCB hDep hSrc => by
        have hLtB : parNodeRank (P := A) (Q := B) ranks (.inr gB) < r := of_decide_eq_true hCB
        have hLt := parAcyclic_left_to_right hAcyc hDep hSrc
        exact decide_eq_true (by omega))
      (outA t) outBt hInitA_t hInitB_t
  let stAPref : Nat → A.State := fun k => if k == t + 1 then stAt' else stA0 k
  let stBPref : Nat → B.State := fun k => if k == t + 1 then stBt' else stB0 k
  let outAPref : Nat → Bits A.nOut := fun k => if k == t then outAt' else outA k
  let outBPref : Nat → Bits B.nOut := fun k => if k == t then outBt' else outB k
  have hPrefSteps : ∀ k ≤ t,
      A.stepRel (wireInP wm (extIn k) (outBPref k)) (stAPref k) (stAPref (k + 1)) (outAPref k) ∧
      B.stepRel (wireInQ wm (extIn k) (outAPref k)) (stBPref k) (stBPref (k + 1)) (outBPref k) := by
    intro k hk
    by_cases heq : k = t
    · subst heq
      have hne : (k == k + 1) = false := beq_false_of_ne (by omega)
      simp only [stAPref, stBPref, outAPref, outBPref, hne, beq_self_eq_true, ↓reduceIte,
        Bool.false_eq_true]
      exact ⟨hSAt, hSBt⟩
    · have hlt : k < t := by omega
      have hne1 : (k == t) = false := beq_false_of_ne heq
      have hne2 : (k == t + 1) = false := beq_false_of_ne (by omega)
      have hne3 : (k + 1 == t + 1) = false := beq_false_of_ne (by omega)
      simp only [stAPref, stBPref, outAPref, outBPref, hne1, hne2, hne3, Bool.false_eq_true,
        ↓reduceIte]
      exact ⟨hStepsA k hk, hStepsB_lt k hlt⟩
  have hInitA' : A.initOk (stAPref 0) := by
    have hne : (0 == t + 1) = false := beq_false_of_ne (by omega)
    simpa [stAPref, hne] using hInitA
  have hInitB' : B.initOk (stBPref 0) := by
    have hne : (0 == t + 1) = false := beq_false_of_ne (by omega)
    simpa [stBPref, hne] using hInitB
  obtain ⟨stA', stB', outA', outB', hIA, hIB, hPrefEq, hAllSteps⟩ :=
    extend_par_infinite wm ranks hAcyc extIn t stAPref stBPref outAPref outBPref
      hInitA' hInitB' hPrefSteps
  refine ⟨stA', stB', outA', outB', hIA, hIB, ?_, ?_, ?_, hAllSteps⟩
  · intro k hk
    have hne : (k == t) = false := beq_false_of_ne (by omega)
    have hEq := hPrefEq k (Nat.le_of_lt hk)
    simp only [outAPref, outBPref, hne, Bool.false_eq_true, ↓reduceIte] at hEq
    exact hEq
  · intro gA hLe
    have hEq := (hPrefEq t (Nat.le_refl t)).1
    have hAt : outA' t = outAt' := by simpa [outAPref] using hEq
    rw [hAt]
    exact hAgAt' gA (decide_eq_true hLe)
  · intro gB hLt
    have hEq := (hPrefEq t (Nat.le_refl t)).2
    have hBt : outB' t = outBt' := by simpa [outBPref] using hEq
    rw [hBt]
    intro j hj
    exact (hAgBt gB hLt j hj).trans (hAgBt' gB (decide_eq_true hLt) j hj)

/-- Right-side symmetric counterpart of `stitch_par_subround`. -/
private theorem stitch_par_subround_right {A B : RModule} (wm : ParWireMap A B) (ranks : Array Nat)
    (hAcyc : checkFieldAcyclic (parInternalEdges A B wm) ranks = true)
    (extIn : Nat → Bits wm.extNIn)
    (outA : Nat → Bits A.nOut) (outB : Nat → Bits B.nOut)
    (t r : Nat)
    (stB0 : Nat → B.State)
    (hInitB : B.initOk (stB0 0))
    (hStepsB : ∀ k ≤ t, B.stepRel (wireInQ wm (extIn k) (outA k)) (stB0 k) (stB0 (k + 1)) (outB k))
    (hSubA : SubRoundTrace A (fun gA => parNodeRank (P := A) (Q := B) ranks (.inl gA)) t r
      (fun k => wireInP wm (extIn k) (outB k)) outA) :
    ∃ (stA' : Nat → A.State) (stB' : Nat → B.State)
      (outA' : Nat → Bits A.nOut) (outB' : Nat → Bits B.nOut),
      A.initOk (stA' 0) ∧ B.initOk (stB' 0) ∧
      (∀ k < t, outA' k = outA k ∧ outB' k = outB k) ∧
      (∀ gA : Fin A.outLayout.fields.size,
        parNodeRank (P := A) (Q := B) ranks (.inl gA) < r →
        AgreeOnField A.outLayout.fields[gA] (outA t) (outA' t)) ∧
      (∀ gB : Fin B.outLayout.fields.size,
        parNodeRank (P := A) (Q := B) ranks (.inr gB) ≤ r →
        AgreeOnField B.outLayout.fields[gB] (outB t) (outB' t)) ∧
      (∀ k : Nat,
        A.stepRel (wireInP wm (extIn k) (outB' k)) (stA' k) (stA' (k + 1)) (outA' k) ∧
        B.stepRel (wireInQ wm (extIn k) (outA' k)) (stB' k) (stB' (k + 1)) (outB' k)) := by
  obtain ⟨stA0, outAt, hInitA, hStepsA_lt, hStepAt, hAgAt⟩ := hSubA
  let coneA : Fin A.outLayout.fields.size → Bool := fun gA =>
    decide (parNodeRank (P := A) (Q := B) ranks (.inl gA) < r)
  let coneB : Fin B.outLayout.fields.size → Bool := fun gB =>
    decide (parNodeRank (P := A) (Q := B) ranks (.inr gB) ≤ r)
  have hInitA_t : ∃ stA' outA',
      A.stepRel (wireInP wm (extIn t) (outB t)) (stA0 t) stA' outA' ∧
      ∀ gA, coneA gA = true → AgreeOnField A.outLayout.fields[gA] outAt outA' :=
    ⟨stA0 (t + 1), outAt, hStepAt, fun _ _ _ _ => rfl⟩
  have hInitB_t := B.causalExtend coneB
    (wireInQ wm (extIn t) (outA t)) (wireInQ wm (extIn t) outAt)
    (stB0 t) (stB0 (t + 1)) (outB t) (hStepsB t (Nat.le_refl t))
    (fun gB hCB fB hDep => by
      cases hSrc : wm.inQ fB with
      | ext e => exact wireInQ_agree_ext wm hSrc (fun _ _ => rfl)
      | peer gA =>
        apply wireInQ_agree_peer wm hSrc
        have hLe : parNodeRank (P := A) (Q := B) ranks (.inr gB) ≤ r := of_decide_eq_true hCB
        have hLt := parAcyclic_left_to_right hAcyc hDep hSrc
        exact hAgAt gA (by dsimp only; omega))
  obtain ⟨stAt', stBt', outAt', outBt', hSAt, hSBt, hAgAt', hAgBt'⟩ :=
    par_subround_fixpoint A B wm ranks hAcyc (extIn t) (stA0 t) (stB0 t) coneA coneB
      (fun gA fA gB hCA hDep hSrc => by
        have hLtA : parNodeRank (P := A) (Q := B) ranks (.inl gA) < r := of_decide_eq_true hCA
        have hLt := parAcyclic_right_to_left hAcyc hDep hSrc
        exact decide_eq_true (by omega))
      (fun gB fB gA hCB hDep hSrc => by
        have hLeB : parNodeRank (P := A) (Q := B) ranks (.inr gB) ≤ r := of_decide_eq_true hCB
        have hLt := parAcyclic_left_to_right hAcyc hDep hSrc
        exact decide_eq_true (by omega))
      outAt (outB t) hInitA_t hInitB_t
  let stAPref : Nat → A.State := fun k => if k == t + 1 then stAt' else stA0 k
  let stBPref : Nat → B.State := fun k => if k == t + 1 then stBt' else stB0 k
  let outAPref : Nat → Bits A.nOut := fun k => if k == t then outAt' else outA k
  let outBPref : Nat → Bits B.nOut := fun k => if k == t then outBt' else outB k
  have hPrefSteps : ∀ k ≤ t,
      A.stepRel (wireInP wm (extIn k) (outBPref k)) (stAPref k) (stAPref (k + 1)) (outAPref k) ∧
      B.stepRel (wireInQ wm (extIn k) (outAPref k)) (stBPref k) (stBPref (k + 1)) (outBPref k) := by
    intro k hk
    by_cases heq : k = t
    · subst heq
      have hne : (k == k + 1) = false := beq_false_of_ne (by omega)
      simp only [stAPref, stBPref, outAPref, outBPref, hne, beq_self_eq_true, ↓reduceIte,
        Bool.false_eq_true]
      exact ⟨hSAt, hSBt⟩
    · have hlt : k < t := by omega
      have hne1 : (k == t) = false := beq_false_of_ne heq
      have hne2 : (k == t + 1) = false := beq_false_of_ne (by omega)
      have hne3 : (k + 1 == t + 1) = false := beq_false_of_ne (by omega)
      simp only [stAPref, stBPref, outAPref, outBPref, hne1, hne2, hne3, Bool.false_eq_true,
        ↓reduceIte]
      exact ⟨hStepsA_lt k hlt, hStepsB k hk⟩
  have hInitA' : A.initOk (stAPref 0) := by
    have hne : (0 == t + 1) = false := beq_false_of_ne (by omega)
    simpa [stAPref, hne] using hInitA
  have hInitB' : B.initOk (stBPref 0) := by
    have hne : (0 == t + 1) = false := beq_false_of_ne (by omega)
    simpa [stBPref, hne] using hInitB
  obtain ⟨stA', stB', outA', outB', hIA, hIB, hPrefEq, hAllSteps⟩ :=
    extend_par_infinite wm ranks hAcyc extIn t stAPref stBPref outAPref outBPref
      hInitA' hInitB' hPrefSteps
  refine ⟨stA', stB', outA', outB', hIA, hIB, ?_, ?_, ?_, hAllSteps⟩
  · intro k hk
    have hne : (k == t) = false := beq_false_of_ne (by omega)
    have hEq := hPrefEq k (Nat.le_of_lt hk)
    simp only [outAPref, outBPref, hne, Bool.false_eq_true, ↓reduceIte] at hEq
    exact hEq
  · intro gA hLt
    have hEq := (hPrefEq t (Nat.le_refl t)).1
    have hAt : outA' t = outAt' := by simpa [outAPref] using hEq
    rw [hAt]
    intro j hj
    exact (hAgAt gA hLt j hj).trans (hAgAt' gA (decide_eq_true hLt) j hj)
  · intro gB hLe
    have hEq := (hPrefEq t (Nat.le_refl t)).2
    have hBt : outB' t = outBt' := by simpa [outBPref] using hEq
    rw [hBt]
    exact hAgBt' gB (decide_eq_true hLe)

/-! ## 3. Alur–Henzinger Theorem 2 — Circular Assume-Guarantee (`<= std3`) -/

/-- **Alur–Henzinger Theorem 2 (Circular Assume-Guarantee on Finite Prefixes, `<= std3`):**
Suppose `P₁, Q₁` share layouts (`inLayout`, `outLayout`), `P₂, Q₂` share layouts, and `wm`,
`ranks` witness acyclicity for `P₁ ‖ Q₂` and `Q₁ ‖ P₂`. If:
1. `P₁ ‖ Q₂ ⊑ Q₁`: every infinite execution of `P₁ ‖ Q₂` projects to a valid trace of `Q₁`,
2. `Q₁ ‖ P₂ ⊑ Q₂`: every infinite execution of `Q₁ ‖ P₂` projects to a valid trace of `Q₂`,
3. `Q₁` and `Q₂` each have at least one valid initial state,
then every infinite execution of `P₁ ‖ P₂` has EVERY finite `T`-cycle prefix admitted by `Q₁ ‖ Q₂`!

Proved by strong lexicographic induction on `(cycle t, sub-round rank r)`. -/
theorem par_circular_ag_prefix {P₁ P₂ Q₁ Q₂ : RModule}
    (wmPP : ParWireMap P₁ P₂) (wmPQ : ParWireMap P₁ Q₂)
    (wmQP : ParWireMap Q₁ P₂) (wmQQ : ParWireMap Q₁ Q₂)
    (ranks : Array Nat)
    (hAcycPQ : checkFieldAcyclic (parInternalEdges P₁ Q₂ wmPQ) ranks = true)
    (hAcycQP : checkFieldAcyclic (parInternalEdges Q₁ P₂ wmQP) ranks = true)
    (hIn1 : P₁.nIn = Q₁.nIn) (hOut1 : P₁.nOut = Q₁.nOut)
    (hIn2 : P₂.nIn = Q₂.nIn) (hOut2 : P₂.nOut = Q₂.nOut)
    (hExtInPQ : wmPP.extNIn = wmPQ.extNIn) (hExtInQP : wmPP.extNIn = wmQP.extNIn)
    (hExtInQQ : wmPP.extNIn = wmQQ.extNIn) (hExtOutQQ : wmPP.extNOut = wmQQ.extNOut)
    (hOutF1 : P₁.outLayout.fields.size = Q₁.outLayout.fields.size)
    (hOutF2 : P₂.outLayout.fields.size = Q₂.outLayout.fields.size)
    (hOutSpan1 : ∀ g : Fin P₁.outLayout.fields.size,
      Q₁.outLayout.fields[g.cast hOutF1] = P₁.outLayout.fields[g])
    (hOutSpan2 : ∀ g : Fin P₂.outLayout.fields.size,
      Q₂.outLayout.fields[g.cast hOutF2] = P₂.outLayout.fields[g])
    (hWirePQ1 : ∀ extIn out2,
      wireInP wmPP extIn out2 = wireInP wmPQ (Bits.cast hExtInPQ extIn) (Bits.cast hOut2 out2))
    (hWirePQ2 : ∀ extIn out1,
      Bits.cast hIn2 (wireInQ wmPP extIn out1) = wireInQ wmPQ (Bits.cast hExtInPQ extIn) out1)
    (hWireQP1 : ∀ extIn out2,
      Bits.cast hIn1 (wireInP wmPP extIn out2) = wireInP wmQP (Bits.cast hExtInQP extIn) out2)
    (hWireQP2 : ∀ extIn out1,
      wireInQ wmPP extIn out1 = wireInQ wmQP (Bits.cast hExtInQP extIn) (Bits.cast hOut1 out1))
    (hWireQQ1 : ∀ extIn out2,
      Bits.cast hIn1 (wireInP wmPP extIn out2) =
        wireInP wmQQ (Bits.cast hExtInQQ extIn) (Bits.cast hOut2 out2))
    (hWireQQ2 : ∀ extIn out1,
      Bits.cast hIn2 (wireInQ wmPP extIn out1) =
        wireInQ wmQQ (Bits.cast hExtInQQ extIn) (Bits.cast hOut1 out1))
    (hWireOutQQ : ∀ out1 out2,
      Bits.cast hExtOutQQ (wireExtOut wmPP out1 out2) =
        wireExtOut wmQQ (Bits.cast hOut1 out1) (Bits.cast hOut2 out2))
    (hInitQ1 : ∃ s, Q₁.initOk s) (hInitQ2 : ∃ s, Q₂.initOk s)
    (hAG1 : ∀ (extIn : Nat → Bits wmPQ.extNIn) (out1 : Nat → Bits P₁.nOut)
        (out2 : Nat → Bits Q₂.nOut) (st1 : Nat → P₁.State) (st2 : Nat → Q₂.State),
      P₁.initOk (st1 0) → Q₂.initOk (st2 0) →
      (∀ k, P₁.stepRel (wireInP wmPQ (extIn k) (out2 k)) (st1 k) (st1 (k + 1)) (out1 k) ∧
            Q₂.stepRel (wireInQ wmPQ (extIn k) (out1 k)) (st2 k) (st2 (k + 1)) (out2 k)) →
      Q₁.ExecTrace (fun k => Bits.cast hIn1 (wireInP wmPQ (extIn k) (out2 k)))
        (fun k => Bits.cast hOut1 (out1 k)))
    (hAG2 : ∀ (extIn : Nat → Bits wmQP.extNIn) (out1 : Nat → Bits Q₁.nOut)
        (out2 : Nat → Bits P₂.nOut) (st1 : Nat → Q₁.State) (st2 : Nat → P₂.State),
      Q₁.initOk (st1 0) → P₂.initOk (st2 0) →
      (∀ k, Q₁.stepRel (wireInP wmQP (extIn k) (out2 k)) (st1 k) (st1 (k + 1)) (out1 k) ∧
            P₂.stepRel (wireInQ wmQP (extIn k) (out1 k)) (st2 k) (st2 (k + 1)) (out2 k)) →
      Q₂.ExecTrace (fun k => Bits.cast hIn2 (wireInQ wmQP (extIn k) (out1 k)))
        (fun k => Bits.cast hOut2 (out2 k)))
    (extIn : Nat → Bits wmPP.extNIn) (out1 : Nat → Bits P₁.nOut) (out2 : Nat → Bits P₂.nOut)
    (stP1 : Nat → P₁.State) (stP2 : Nat → P₂.State)
    (hInitP1 : P₁.initOk (stP1 0)) (hInitP2 : P₂.initOk (stP2 0))
    (hStepsPP : ∀ k : Nat,
      P₁.stepRel (wireInP wmPP (extIn k) (out2 k)) (stP1 k) (stP1 (k + 1)) (out1 k) ∧
      P₂.stepRel (wireInQ wmPP (extIn k) (out1 k)) (stP2 k) (stP2 (k + 1)) (out2 k)) :
    ∀ T : Nat,
      Q₁.PrefixTrace T (fun k => Bits.cast hIn1 (wireInP wmPP (extIn k) (out2 k)))
        (fun k => Bits.cast hOut1 (out1 k)) ∧
      Q₂.PrefixTrace T (fun k => Bits.cast hIn2 (wireInQ wmPP (extIn k) (out1 k)))
        (fun k => Bits.cast hOut2 (out2 k)) ∧
      (∀ (ranksQ : Array Nat)
        (hAcycQ : checkFieldAcyclic (parInternalEdges Q₁ Q₂ wmQQ) ranksQ = true),
        (par Q₁ Q₂ wmQQ ranksQ hAcycQ).PrefixTrace T
          (fun k => Bits.cast hExtInQQ (extIn k))
          (fun k => Bits.cast hExtOutQQ (wireExtOut wmPP (out1 k) (out2 k)))) := by
  let trIn1 : Nat → Bits Q₁.nIn := fun k => Bits.cast hIn1 (wireInP wmPP (extIn k) (out2 k))
  let trOut1 : Nat → Bits Q₁.nOut := fun k => Bits.cast hOut1 (out1 k)
  let trIn2 : Nat → Bits Q₂.nIn := fun k => Bits.cast hIn2 (wireInQ wmPP (extIn k) (out1 k))
  let trOut2 : Nat → Bits Q₂.nOut := fun k => Bits.cast hOut2 (out2 k)
  let rank1 : Fin Q₁.outLayout.fields.size → Nat := fun g =>
    parNodeRank (P := Q₁) (Q := P₂) ranks (.inl g)
  let rank2 : Fin Q₂.outLayout.fields.size → Nat := fun g =>
    parNodeRank (P := P₁) (Q := Q₂) ranks (.inr g)
  have hRank1Eq : ∀ gP : Fin P₁.outLayout.fields.size,
      parNodeRank (P := P₁) (Q := Q₂) ranks (.inl gP) = rank1 (gP.cast hOutF1) := fun _ => rfl
  have hRank2Eq : ∀ gP : Fin P₂.outLayout.fields.size,
      parNodeRank (P := Q₁) (Q := P₂) ranks (.inr gP) = rank2 (gP.cast hOutF2) := by
    intro gP
    simp only [rank2, parNodeRank, parNodeId, parRightId, hOutF1, Fin.val_cast]
  have hMax : ∃ M : Nat,
      (∀ g1 : Fin Q₁.outLayout.fields.size, rank1 g1 < M) ∧
      (∀ g2 : Fin Q₂.outLayout.fields.size, rank2 g2 < M) := by
    refine ⟨Nat.max (parMaxRank Q₁ P₂ ranks) (parMaxRank P₁ Q₂ ranks), fun g1 => ?_, fun g2 => ?_⟩
    · have hFoldMax : ∀ {α : Type} (xs : List α) (f : α → Nat) (init : Nat),
          init ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init ∧
          ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init := by
        intro α xs f init
        induction xs generalizing init with
        | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
        | cons y ys ih =>
          simp only [List.foldl_cons]
          obtain ⟨h1, h2⟩ := ih (Nat.max init (f y))
          refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hm
          · exact Nat.le_trans (Nat.le_max_right _ _) h1
          · exact h2 x hm
      have h1 := (hFoldMax (List.finRange Q₁.outLayout.fields.size)
        (fun g => parNodeRank (P := Q₁) (Q := P₂) ranks (.inl g)) 0).2 g1 (List.mem_finRange g1)
      have h2 := (hFoldMax (List.finRange P₂.outLayout.fields.size)
        (fun g => parNodeRank (P := Q₁) (Q := P₂) ranks (.inr g))
        ((List.finRange Q₁.outLayout.fields.size).foldl
          (fun acc g => Nat.max acc (parNodeRank (P := Q₁) (Q := P₂) ranks (.inl g))) 0)).1
      have h3 : rank1 g1 < parMaxRank Q₁ P₂ ranks := by
        unfold parMaxRank; exact Nat.lt_succ_of_le (Nat.le_trans h1 h2)
      exact Nat.lt_of_lt_of_le h3 (Nat.le_max_left _ _)
    · have hFoldMax : ∀ {α : Type} (xs : List α) (f : α → Nat) (init : Nat),
          init ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init ∧
          ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init := by
        intro α xs f init
        induction xs generalizing init with
        | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
        | cons y ys ih =>
          simp only [List.foldl_cons]
          obtain ⟨h1, h2⟩ := ih (Nat.max init (f y))
          refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hm
          · exact Nat.le_trans (Nat.le_max_right _ _) h1
          · exact h2 x hm
      have h1 := (hFoldMax (List.finRange Q₂.outLayout.fields.size)
        (fun g => parNodeRank (P := P₁) (Q := Q₂) ranks (.inr g))
        ((List.finRange P₁.outLayout.fields.size).foldl
          (fun acc g => Nat.max acc (parNodeRank (P := P₁) (Q := Q₂) ranks (.inl g))) 0)).2
        g2 (List.mem_finRange g2)
      have h3 : rank2 g2 < parMaxRank P₁ Q₂ ranks := by
        unfold parMaxRank; exact Nat.lt_succ_of_le h1
      exact Nat.lt_of_lt_of_le h3 (Nat.le_max_right _ _)
  obtain ⟨M, hM1, hM2⟩ := hMax
  -- Cast helper for AgreeOnField across hOut1 / hOut2
  have hAgCast1 : ∀ (a b : Bits P₁.nOut) (g : Fin P₁.outLayout.fields.size),
      AgreeOnField P₁.outLayout.fields[g] a b →
      AgreeOnField Q₁.outLayout.fields[g.cast hOutF1] (Bits.cast hOut1 a) (Bits.cast hOut1 b) := by
    intro a b g hAg j hj
    rw [hOutSpan1 g] at hj
    exact hAg (j.cast hOut1.symm) hj
  have hAgCast2 : ∀ (a b : Bits P₂.nOut) (g : Fin P₂.outLayout.fields.size),
      AgreeOnField P₂.outLayout.fields[g] a b →
      AgreeOnField Q₂.outLayout.fields[g.cast hOutF2] (Bits.cast hOut2 a) (Bits.cast hOut2 b) := by
    intro a b g hAg j hj
    rw [hOutSpan2 g] at hj
    exact hAg (j.cast hOut2.symm) hj
  -- Step lemma: given SubRoundTrace for both Q₁ and Q₂ at (t, r), advance BOTH to (t, r + 1)!
  have hAdvance : ∀ t r,
      SubRoundTrace Q₁ rank1 t r trIn1 trOut1 →
      SubRoundTrace Q₂ rank2 t r trIn2 trOut2 →
      SubRoundTrace Q₁ rank1 t (r + 1) trIn1 trOut1 ∧
      SubRoundTrace Q₂ rank2 t (r + 1) trIn2 trOut2 := by
    intro t r hSR1 hSR2
    constructor
    · -- Stitch P₁ ‖ Q₂ at (t, r) → apply hAG1 → causalExtend Q₁ to trIn1 t!
      have hSub2' : SubRoundTrace Q₂ rank2 t r
          (fun k => wireInQ wmPQ (Bits.cast hExtInPQ (extIn k)) (out1 k)) trOut2 := by
        have hEq : (fun k => wireInQ wmPQ (Bits.cast hExtInPQ (extIn k)) (out1 k)) = trIn2 := by
          funext k; exact (hWirePQ2 (extIn k) (out1 k)).symm
        rw [hEq]; exact hSR2
      have hStepsP1' : ∀ k ≤ t,
          P₁.stepRel (wireInP wmPQ (Bits.cast hExtInPQ (extIn k)) (trOut2 k))
            (stP1 k) (stP1 (k + 1)) (out1 k) := by
        intro k _
        rw [← hWirePQ1 (extIn k) (out2 k)]
        exact (hStepsPP k).1
      obtain ⟨stA', stB', out1', out2', hIA', hIB', hLtEq, hAg1', hAg2', hAll'⟩ :=
        stitch_par_subround wmPQ ranks hAcycPQ
          (fun k => Bits.cast hExtInPQ (extIn k)) out1 trOut2 t r stP1 hInitP1 hStepsP1' hSub2'
      obtain ⟨stQ1, hIQ1, hSQ1⟩ := hAG1 _ out1' out2' stA' stB' hIA' hIB' hAll'
      let S1 : Fin Q₁.outLayout.fields.size → Bool := fun g => decide (rank1 g < r + 1)
      have hStepQ1_t := hSQ1 t
      obtain ⟨stQ1_t', outQ1_t, hSQ1_t', hAgQ1_t⟩ :=
        Q₁.causalExtend S1
          (Bits.cast hIn1 (wireInP wmPQ (Bits.cast hExtInPQ (extIn t)) (out2' t)))
          (trIn1 t) (stQ1 t) (stQ1 (t + 1)) (Bits.cast hOut1 (out1' t)) hStepQ1_t
          (fun g1 hSg f1 hDep => by
            have hLe1 : rank1 g1 ≤ r := Nat.lt_succ_iff.mp (of_decide_eq_true hSg)
            have hTr1Eq : trIn1 t =
                Bits.cast hIn1 (wireInP wmPQ (Bits.cast hExtInPQ (extIn t)) (trOut2 t)) := by
              dsimp only [trIn1, trOut2]; rw [hWirePQ1]
            rw [hTr1Eq]
            have hEq1 : Bits.cast hIn1 (wireInP wmPQ (Bits.cast hExtInPQ (extIn t)) (out2' t)) =
                wireInP wmQP (Bits.cast hExtInQP (extIn t)) (Bits.cast hOut2.symm (out2' t)) := by
              have hc : Bits.cast hOut2 (Bits.cast hOut2.symm (out2' t)) = out2' t := by
                funext i; rfl
              conv => lhs; rw [← hc]
              rw [← hWirePQ1, hWireQP1]
            have hEq2 : Bits.cast hIn1 (wireInP wmPQ (Bits.cast hExtInPQ (extIn t)) (trOut2 t)) =
                wireInP wmQP (Bits.cast hExtInQP (extIn t)) (out2 t) := by
              dsimp only [trOut2]; rw [← hWirePQ1, hWireQP1]
            rw [hEq1, hEq2]
            cases hSrc : wmQP.inP f1 with
            | ext e => exact wireInP_agree_ext wmQP hSrc (fun _ _ => rfl)
            | peer gP2 =>
              apply wireInP_agree_peer wmQP hSrc
              have hLt2 := parAcyclic_right_to_left hAcycQP hDep hSrc
              have hLt2' : rank2 (gP2.cast hOutF2) < r := by
                rw [← hRank2Eq gP2]; exact Nat.lt_of_lt_of_le hLt2 hLe1
              have hAg := hAg2' (gP2.cast hOutF2) hLt2'
              intro j hj
              have hj2 : Q₂.outLayout.fields[gP2.cast hOutF2].contains j.val = true := by
                rw [hOutSpan2 gP2]; exact hj
              have hbit := hAg (j.cast hOut2) hj2
              dsimp only [trOut2, Bits.cast] at hbit ⊢
              exact hbit.symm)
      refine ⟨fun k => if k == t + 1 then stQ1_t' else stQ1 k, outQ1_t, ?_, ?_, ?_, ?_⟩
      · have hne : (0 == t + 1) = false := beq_false_of_ne (by omega)
        simpa [hne] using hIQ1
      · intro k hk
        have hne1 : (k == t + 1) = false := beq_false_of_ne (by omega)
        have hne2 : (k + 1 == t + 1) = false := beq_false_of_ne (by omega)
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
        have hkStep := hSQ1 k
        dsimp only at hkStep
        obtain ⟨h1Eq, h2Eq⟩ := hLtEq k hk
        rw [h1Eq, h2Eq] at hkStep
        have hInEq : Bits.cast hIn1 (wireInP wmPQ (Bits.cast hExtInPQ (extIn k)) (trOut2 k)) =
            trIn1 k := by
          dsimp only [trIn1, trOut2]; rw [← hWirePQ1]
        rw [hInEq] at hkStep
        exact hkStep
      · have hne : (t == t + 1) = false := beq_false_of_ne (by omega)
        simpa [hne, beq_self_eq_true] using hSQ1_t'
      · intro g1 hLt1
        have hSg : S1 g1 = true := decide_eq_true hLt1
        have hAgB := hAgQ1_t g1 hSg
        let gP1 : Fin P₁.outLayout.fields.size := g1.cast hOutF1.symm
        have hCastEq : gP1.cast hOutF1 = g1 := by ext; rfl
        have hLeP1 : parNodeRank (P := P₁) (Q := Q₂) ranks (.inl gP1) ≤ r := by
          rw [hRank1Eq gP1, hCastEq]; omega
        have hAgA := hAgCast1 (out1 t) (out1' t) gP1 (hAg1' gP1 hLeP1)
        intro j hj
        have hj' : Q₁.outLayout.fields[gP1.cast hOutF1].contains j.val = true := by
          simpa [hCastEq] using hj
        exact (hAgA j hj').trans (hAgB j hj)
    · -- Symmetric: stitch Q₁ ‖ P₂ at (t, r) → apply hAG2 → causalExtend Q₂ to trIn2 t!
      have hSub1' : SubRoundTrace Q₁ rank1 t r
          (fun k => wireInP wmQP (Bits.cast hExtInQP (extIn k)) (out2 k)) trOut1 := by
        have hEq : (fun k => wireInP wmQP (Bits.cast hExtInQP (extIn k)) (out2 k)) = trIn1 := by
          funext k; exact (hWireQP1 (extIn k) (out2 k)).symm
        rw [hEq]; exact hSR1
      have hStepsP2' : ∀ k ≤ t,
          P₂.stepRel (wireInQ wmQP (Bits.cast hExtInQP (extIn k)) (trOut1 k))
            (stP2 k) (stP2 (k + 1)) (out2 k) := by
        intro k _
        rw [← hWireQP2 (extIn k) (out1 k)]
        exact (hStepsPP k).2
      obtain ⟨st1', st2', out1', out2', hI1, hI2, hLtEq, hAg1', hAg2', hAll'⟩ :=
        stitch_par_subround_right wmQP ranks hAcycQP
          (fun k => Bits.cast hExtInQP (extIn k)) trOut1 out2 t r stP2 hInitP2 hStepsP2' hSub1'
      obtain ⟨stQ2, hIQ2, hSQ2⟩ := hAG2 _ out1' out2' st1' st2' hI1 hI2 hAll'
      let S2 : Fin Q₂.outLayout.fields.size → Bool := fun g => decide (rank2 g < r + 1)
      have hStepQ2_t := hSQ2 t
      obtain ⟨stQ2_t', outQ2_t, hSQ2_t', hAgQ2_t⟩ :=
        Q₂.causalExtend S2
          (Bits.cast hIn2 (wireInQ wmQP (Bits.cast hExtInQP (extIn t)) (out1' t)))
          (trIn2 t) (stQ2 t) (stQ2 (t + 1)) (Bits.cast hOut2 (out2' t)) hStepQ2_t
          (fun g2 hSg f2 hDep => by
            have hLe2 : rank2 g2 ≤ r := Nat.lt_succ_iff.mp (of_decide_eq_true hSg)
            have hEq1 : Bits.cast hIn2 (wireInQ wmQP (Bits.cast hExtInQP (extIn t)) (out1' t)) =
                wireInQ wmPQ (Bits.cast hExtInPQ (extIn t)) (Bits.cast hOut1.symm (out1' t)) := by
              have hc : Bits.cast hOut1 (Bits.cast hOut1.symm (out1' t)) = out1' t := by
                funext i; rfl
              conv => lhs; rw [← hc]
              rw [← hWireQP2, hWirePQ2]
            have hEq2 : trIn2 t = wireInQ wmPQ (Bits.cast hExtInPQ (extIn t)) (out1 t) :=
              hWirePQ2 (extIn t) (out1 t)
            rw [hEq1, hEq2]
            cases hSrc : wmPQ.inQ f2 with
            | ext e => exact wireInQ_agree_ext wmPQ hSrc (fun _ _ => rfl)
            | peer gP1 =>
              apply wireInQ_agree_peer wmPQ hSrc
              have hLt1 := parAcyclic_left_to_right hAcycPQ hDep hSrc
              have hLt1' : rank1 (gP1.cast hOutF1) < r := by
                rw [← hRank1Eq gP1]; exact Nat.lt_of_lt_of_le hLt1 hLe2
              have hAg := hAg1' (gP1.cast hOutF1) hLt1'
              intro j hj
              have hj1 : Q₁.outLayout.fields[gP1.cast hOutF1].contains j.val = true := by
                rw [hOutSpan1 gP1]; exact hj
              have hbit := hAg (j.cast hOut1) hj1
              dsimp only [trOut1, Bits.cast] at hbit ⊢
              exact hbit.symm)
      refine ⟨fun k => if k == t + 1 then stQ2_t' else stQ2 k, outQ2_t, ?_, ?_, ?_, ?_⟩
      · have hne : (0 == t + 1) = false := beq_false_of_ne (by omega)
        simpa [hne] using hIQ2
      · intro k hk
        have hne1 : (k == t + 1) = false := beq_false_of_ne (by omega)
        have hne2 : (k + 1 == t + 1) = false := beq_false_of_ne (by omega)
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
        have hkStep := hSQ2 k
        dsimp only at hkStep
        obtain ⟨h1Eq, h2Eq⟩ := hLtEq k hk
        rw [h1Eq, h2Eq] at hkStep
        have hInEq : Bits.cast hIn2 (wireInQ wmQP (Bits.cast hExtInQP (extIn k)) (trOut1 k)) =
            trIn2 k := by
          dsimp only [trIn2, trOut1]; rw [← hWireQP2]
        rw [hInEq] at hkStep
        exact hkStep
      · have hne : (t == t + 1) = false := beq_false_of_ne (by omega)
        simpa [hne, beq_self_eq_true] using hSQ2_t'
      · intro g2 hLt2
        have hSg : S2 g2 = true := decide_eq_true hLt2
        have hAgB := hAgQ2_t g2 hSg
        let gP2 : Fin P₂.outLayout.fields.size := g2.cast hOutF2.symm
        have hCastEq : gP2.cast hOutF2 = g2 := by ext; rfl
        have hLeP2 : parNodeRank (P := Q₁) (Q := P₂) ranks (.inr gP2) ≤ r := by
          rw [hRank2Eq gP2, hCastEq]; omega
        have hAgA := hAgCast2 (out2 t) (out2' t) gP2 (hAg2' gP2 hLeP2)
        intro j hj
        have hj' : Q₂.outLayout.fields[gP2.cast hOutF2].contains j.val = true := by
          simpa [hCastEq] using hj
        exact (hAgA j hj').trans (hAgB j hj)
  -- Outer induction on cycle `T`:
  have hMain : ∀ T : Nat, Q₁.PrefixTrace T trIn1 trOut1 ∧ Q₂.PrefixTrace T trIn2 trOut2 := by
    intro T
    induction T with
    | zero =>
      have hBase0 : SubRoundTrace Q₁ rank1 0 0 trIn1 trOut1 ∧
          SubRoundTrace Q₂ rank2 0 0 trIn2 trOut2 := by
        obtain ⟨s1, hs1⟩ := hInitQ1
        obtain ⟨s2, hs2⟩ := hInitQ2
        obtain ⟨s1', o1, h1⟩ := Q₁.receptive (trIn1 0) s1
        obtain ⟨s2', o2, h2⟩ := Q₂.receptive (trIn2 0) s2
        refine ⟨⟨fun k => if k == 0 then s1 else s1', o1, by simpa using hs1,
            fun k hk => by omega, by simpa using h1, fun g hg => by omega⟩,
          ⟨fun k => if k == 0 then s2 else s2', o2, by simpa using hs2,
            fun k hk => by omega, by simpa using h2, fun g hg => by omega⟩⟩
      have hAtR : ∀ r, SubRoundTrace Q₁ rank1 0 r trIn1 trOut1 ∧
          SubRoundTrace Q₂ rank2 0 r trIn2 trOut2 := by
        intro r
        induction r with
        | zero => exact hBase0
        | succ r' ih => exact hAdvance 0 r' ih.1 ih.2
      obtain ⟨⟨st1, o1, hI1, _, hS1, hA1⟩, ⟨st2, o2, hI2, _, hS2, hA2⟩⟩ := hAtR M
      have hO1 : o1 = trOut1 0 := by
        funext j; exact (hA1 (ownerField Q₁.outLayout j) (hM1 _) j (ownerField_contains _ j)).symm
      have hO2 : o2 = trOut2 0 := by
        funext j; exact (hA2 (ownerField Q₂.outLayout j) (hM2 _) j (ownerField_contains _ j)).symm
      rw [hO1] at hS1; rw [hO2] at hS2
      exact ⟨⟨st1, hI1, fun k hk => by cases Nat.le_zero.mp hk; exact hS1⟩,
             ⟨st2, hI2, fun k hk => by cases Nat.le_zero.mp hk; exact hS2⟩⟩
    | succ T ih =>
      obtain ⟨⟨st1, hI1, hS1⟩, ⟨st2, hI2, hS2⟩⟩ := ih
      obtain ⟨s1', o1, hN1⟩ := Q₁.receptive (trIn1 (T + 1)) (st1 (T + 1))
      obtain ⟨s2', o2, hN2⟩ := Q₂.receptive (trIn2 (T + 1)) (st2 (T + 1))
      have hBase : SubRoundTrace Q₁ rank1 (T + 1) 0 trIn1 trOut1 ∧
          SubRoundTrace Q₂ rank2 (T + 1) 0 trIn2 trOut2 := by
        refine ⟨⟨fun k => if k == T + 2 then s1' else st1 k, o1,
            by have hne : (0 == T + 2) = false := beq_false_of_ne (by omega); simpa [hne] using hI1,
            fun k hk => by
              have hne1 : (k == T + 2) = false := beq_false_of_ne (by omega)
              have hne2 : (k + 1 == T + 2) = false := beq_false_of_ne (by omega)
              simpa [hne1, hne2] using hS1 k (Nat.lt_succ_iff.mp hk),
            by have hne : (T + 1 == T + 2) = false := beq_false_of_ne (by omega)
               simpa [hne] using hN1,
            fun _ hg => by omega⟩,
          ⟨fun k => if k == T + 2 then s2' else st2 k, o2,
            by have hne : (0 == T + 2) = false := beq_false_of_ne (by omega); simpa [hne] using hI2,
            fun k hk => by
              have hne1 : (k == T + 2) = false := beq_false_of_ne (by omega)
              have hne2 : (k + 1 == T + 2) = false := beq_false_of_ne (by omega)
              simpa [hne1, hne2] using hS2 k (Nat.lt_succ_iff.mp hk),
            by have hne : (T + 1 == T + 2) = false := beq_false_of_ne (by omega)
               simpa [hne] using hN2,
            fun _ hg => by omega⟩⟩
      have hAtR : ∀ r, SubRoundTrace Q₁ rank1 (T + 1) r trIn1 trOut1 ∧
          SubRoundTrace Q₂ rank2 (T + 1) r trIn2 trOut2 := by
        intro r
        induction r with
        | zero => exact hBase
        | succ r' ihR => exact hAdvance (T + 1) r' ihR.1 ihR.2
      obtain ⟨⟨st1', o1', hI1', hLt1', hS1', hA1'⟩, ⟨st2', o2', hI2', hLt2', hS2', hA2'⟩⟩ := hAtR M
      have hO1' : o1' = trOut1 (T + 1) := by
        funext j; exact (hA1' (ownerField Q₁.outLayout j) (hM1 _) j (ownerField_contains _ j)).symm
      have hO2' : o2' = trOut2 (T + 1) := by
        funext j; exact (hA2' (ownerField Q₂.outLayout j) (hM2 _) j (ownerField_contains _ j)).symm
      rw [hO1'] at hS1'; rw [hO2'] at hS2'
      refine ⟨⟨st1', hI1', fun k hk => ?_⟩, ⟨st2', hI2', fun k hk => ?_⟩⟩
      · by_cases heq : k = T + 1
        · subst heq; exact hS1'
        · exact hLt1' k (by omega)
      · by_cases heq : k = T + 1
        · subst heq; exact hS2'
        · exact hLt2' k (by omega)
  intro T
  obtain ⟨hQ1, hQ2⟩ := hMain T
  refine ⟨hQ1, hQ2, fun ranksQ hAcycQ => ?_⟩
  obtain ⟨stQ1, hI1, hS1⟩ := hQ1
  obtain ⟨stQ2, hI2, hS2⟩ := hQ2
  refine ⟨fun k => (stQ1 k, stQ2 k), ⟨hI1, hI2⟩, fun k hk => ?_⟩
  refine ⟨trOut1 k, trOut2 k, ?_, ?_, ?_⟩
  · have h1 := hS1 k hk
    dsimp only [trIn1, trOut2] at h1 ⊢
    rw [hWireQQ1] at h1
    exact h1
  · have h2 := hS2 k hk
    dsimp only [trIn2, trOut1] at h2 ⊢
    rw [hWireQQ2] at h2
    exact h2
  · dsimp only [trOut1, trOut2]
    exact hWireOutQQ (out1 k) (out2 k)

/-- **Alur–Henzinger Theorem 2 (Infinite-Trace Circular Assume-Guarantee, `<= std3`):**
For `TraceClosed` specs `Q₁, Q₂` (such as deterministic/reset-initialized `SeqCircuit` or
`Quartz` specs), lifts `par_circular_ag_prefix` directly to full infinite-trace refinement
`P₁ ‖ P₂ ⊑ Q₁ ‖ Q₂`! -/
theorem par_circular_ag {P₁ P₂ Q₁ Q₂ : RModule}
    (wmPP : ParWireMap P₁ P₂) (wmPQ : ParWireMap P₁ Q₂)
    (wmQP : ParWireMap Q₁ P₂) (wmQQ : ParWireMap Q₁ Q₂)
    (ranks ranksPP ranksQQ : Array Nat)
    (hAcycPP : checkFieldAcyclic (parInternalEdges P₁ P₂ wmPP) ranksPP = true)
    (hAcycPQ : checkFieldAcyclic (parInternalEdges P₁ Q₂ wmPQ) ranks = true)
    (hAcycQP : checkFieldAcyclic (parInternalEdges Q₁ P₂ wmQP) ranks = true)
    (hAcycQQ : checkFieldAcyclic (parInternalEdges Q₁ Q₂ wmQQ) ranksQQ = true)
    (hIn1 : P₁.nIn = Q₁.nIn) (hOut1 : P₁.nOut = Q₁.nOut)
    (hIn2 : P₂.nIn = Q₂.nIn) (hOut2 : P₂.nOut = Q₂.nOut)
    (hExtInPQ : wmPP.extNIn = wmPQ.extNIn) (hExtInQP : wmPP.extNIn = wmQP.extNIn)
    (hExtInQQ : wmPP.extNIn = wmQQ.extNIn) (hExtOutQQ : wmPP.extNOut = wmQQ.extNOut)
    (hOutF1 : P₁.outLayout.fields.size = Q₁.outLayout.fields.size)
    (hOutF2 : P₂.outLayout.fields.size = Q₂.outLayout.fields.size)
    (hOutSpan1 : ∀ g : Fin P₁.outLayout.fields.size,
      Q₁.outLayout.fields[g.cast hOutF1] = P₁.outLayout.fields[g])
    (hOutSpan2 : ∀ g : Fin P₂.outLayout.fields.size,
      Q₂.outLayout.fields[g.cast hOutF2] = P₂.outLayout.fields[g])
    (hWirePQ1 : ∀ extIn out2,
      wireInP wmPP extIn out2 = wireInP wmPQ (Bits.cast hExtInPQ extIn) (Bits.cast hOut2 out2))
    (hWirePQ2 : ∀ extIn out1,
      Bits.cast hIn2 (wireInQ wmPP extIn out1) = wireInQ wmPQ (Bits.cast hExtInPQ extIn) out1)
    (hWireQP1 : ∀ extIn out2,
      Bits.cast hIn1 (wireInP wmPP extIn out2) = wireInP wmQP (Bits.cast hExtInQP extIn) out2)
    (hWireQP2 : ∀ extIn out1,
      wireInQ wmPP extIn out1 = wireInQ wmQP (Bits.cast hExtInQP extIn) (Bits.cast hOut1 out1))
    (hWireQQ1 : ∀ extIn out2,
      Bits.cast hIn1 (wireInP wmPP extIn out2) =
        wireInP wmQQ (Bits.cast hExtInQQ extIn) (Bits.cast hOut2 out2))
    (hWireQQ2 : ∀ extIn out1,
      Bits.cast hIn2 (wireInQ wmPP extIn out1) =
        wireInQ wmQQ (Bits.cast hExtInQQ extIn) (Bits.cast hOut1 out1))
    (hWireOutQQ : ∀ out1 out2,
      Bits.cast hExtOutQQ (wireExtOut wmPP out1 out2) =
        wireExtOut wmQQ (Bits.cast hOut1 out1) (Bits.cast hOut2 out2))
    (hInitQ1 : ∃ s, Q₁.initOk s) (hInitQ2 : ∃ s, Q₂.initOk s)
    (hClosed1 : Q₁.TraceClosed) (hClosed2 : Q₂.TraceClosed)
    (hAG1 : ∀ (extIn : Nat → Bits wmPQ.extNIn) (out1 : Nat → Bits P₁.nOut)
        (out2 : Nat → Bits Q₂.nOut) (st1 : Nat → P₁.State) (st2 : Nat → Q₂.State),
      P₁.initOk (st1 0) → Q₂.initOk (st2 0) →
      (∀ k, P₁.stepRel (wireInP wmPQ (extIn k) (out2 k)) (st1 k) (st1 (k + 1)) (out1 k) ∧
            Q₂.stepRel (wireInQ wmPQ (extIn k) (out1 k)) (st2 k) (st2 (k + 1)) (out2 k)) →
      Q₁.ExecTrace (fun k => Bits.cast hIn1 (wireInP wmPQ (extIn k) (out2 k)))
        (fun k => Bits.cast hOut1 (out1 k)))
    (hAG2 : ∀ (extIn : Nat → Bits wmQP.extNIn) (out1 : Nat → Bits Q₁.nOut)
        (out2 : Nat → Bits P₂.nOut) (st1 : Nat → Q₁.State) (st2 : Nat → P₂.State),
      Q₁.initOk (st1 0) → P₂.initOk (st2 0) →
      (∀ k, Q₁.stepRel (wireInP wmQP (extIn k) (out2 k)) (st1 k) (st1 (k + 1)) (out1 k) ∧
            P₂.stepRel (wireInQ wmQP (extIn k) (out1 k)) (st2 k) (st2 (k + 1)) (out2 k)) →
      Q₂.ExecTrace (fun k => Bits.cast hIn2 (wireInQ wmQP (extIn k) (out1 k)))
        (fun k => Bits.cast hOut2 (out2 k))) :
    Refines (par P₁ P₂ wmPP ranksPP hAcycPP) (par Q₁ Q₂ wmQQ ranksQQ hAcycQQ)
      hExtInQQ hExtOutQQ := by
  intro extIn extOut ⟨trSt, hInit, hStep⟩
  have hWit : ∀ t, ∃ p : Bits P₁.nOut × Bits P₂.nOut,
      P₁.stepRel (wireInP wmPP (extIn t) p.2) (trSt t).1 (trSt (t + 1)).1 p.1 ∧
      P₂.stepRel (wireInQ wmPP (extIn t) p.1) (trSt t).2 (trSt (t + 1)).2 p.2 ∧
      extOut t = wireExtOut wmPP p.1 p.2 := fun t => by
    rcases hStep t with ⟨o1, o2, h1, h2, h3⟩; exact ⟨(o1, o2), h1, h2, h3⟩
  let out1 : Nat → Bits P₁.nOut := fun t => (Classical.choose (hWit t)).1
  let out2 : Nat → Bits P₂.nOut := fun t => (Classical.choose (hWit t)).2
  have hSpec : ∀ t,
      P₁.stepRel (wireInP wmPP (extIn t) (out2 t)) (trSt t).1 (trSt (t + 1)).1 (out1 t) ∧
      P₂.stepRel (wireInQ wmPP (extIn t) (out1 t)) (trSt t).2 (trSt (t + 1)).2 (out2 t) ∧
      extOut t = wireExtOut wmPP (out1 t) (out2 t) := fun t => Classical.choose_spec (hWit t)
  have hPref := par_circular_ag_prefix wmPP wmPQ wmQP wmQQ ranks hAcycPQ hAcycQP
    hIn1 hOut1 hIn2 hOut2 hExtInPQ hExtInQP hExtInQQ hExtOutQQ
    hOutF1 hOutF2 hOutSpan1 hOutSpan2 hWirePQ1 hWirePQ2 hWireQP1 hWireQP2
    hWireQQ1 hWireQQ2 hWireOutQQ hInitQ1 hInitQ2 hAG1 hAG2
    extIn out1 out2 (fun t => (trSt t).1) (fun t => (trSt t).2) hInit.1 hInit.2
    (fun t => ⟨(hSpec t).1, (hSpec t).2.1⟩)
  obtain ⟨stQ1, hIQ1, hSQ1⟩ := hClosed1 _ _ (fun T => (hPref T).1)
  obtain ⟨stQ2, hIQ2, hSQ2⟩ := hClosed2 _ _ (fun T => (hPref T).2.1)
  refine ⟨fun t => (stQ1 t, stQ2 t), ⟨hIQ1, hIQ2⟩, fun t => ?_⟩
  refine ⟨Bits.cast hOut1 (out1 t), Bits.cast hOut2 (out2 t), ?_, ?_, ?_⟩
  · have h1 := hSQ1 t; dsimp only at h1 ⊢
    have hw := hWireQQ1 (extIn t) (out2 t); rw [hw] at h1; exact h1
  · have h2 := hSQ2 t; dsimp only at h2 ⊢
    have hw := hWireQQ2 (extIn t) (out1 t); rw [hw] at h2; exact h2
  · change Bits.cast hExtOutQQ (extOut t) = _
    rw [(hSpec t).2.2, hWireOutQQ]

/-! ## 4. Dynamic Sibling Guarantee-to-Assumption Circular & Non-Circular AG (`<= std3`) -/

/-- **Circular Sibling Guarantee-to-Assumption AG (`par_assume_guarantee`, `<= std3`):**
Discharges dynamic sibling protocol invariants across bidirectional `valid`/`ready` false cycles
by strong induction on `(cycle t, sub-round rank r)`:
- `G1 t r` and `G2 t r` are stratified protocol guarantees on cycles `0 .. t` up to sub-round
  rank `r` (with `maxR` exceeding all ranks).
- At each `(t, r)`, `P₁`'s guarantee at rank `r` follows from `extAssume`, previous cycles `< t`,
  and `P₂`'s guarantee at ranks `< r` (and symmetrically for `P₂`).
- Once both `G1 t maxR` and `G2 t maxR` hold at cycle `t`, they discharge `P₁.assume` and
  `P₂.assume` at cycle `t`!
- Combining with assumed leaf refinements `AssumedRefines P₁ Q₁` and `AssumedRefines P₂ Q₂`
  proves `AssumedRefines (P₁ ‖ P₂) (Q₁ ‖ Q₂)` under `extAssume`! -/
theorem par_assume_guarantee {P₁ P₂ Q₁ Q₂ : RModule}
    (wmP : ParWireMap P₁ P₂) (wmQ : ParWireMap Q₁ Q₂)
    {ranksP ranksQ : Array Nat}
    (hAcycP : checkFieldAcyclic (parInternalEdges P₁ P₂ wmP) ranksP = true)
    (hAcycQ : checkFieldAcyclic (parInternalEdges Q₁ Q₂ wmQ) ranksQ = true)
    (extAssume : Bits wmP.extNIn → P₁.State × P₂.State → Prop)
    (hIn1 : P₁.nIn = Q₁.nIn) (hOut1 : P₁.nOut = Q₁.nOut)
    (hIn2 : P₂.nIn = Q₂.nIn) (hOut2 : P₂.nOut = Q₂.nOut)
    (hExtIn : wmP.extNIn = wmQ.extNIn) (hExtOut : wmP.extNOut = wmQ.extNOut)
    (hWire1 : ∀ extIn out2,
      Bits.cast hIn1 (wireInP wmP extIn out2) =
        wireInP wmQ (Bits.cast hExtIn extIn) (Bits.cast hOut2 out2))
    (hWire2 : ∀ extIn out1,
      Bits.cast hIn2 (wireInQ wmP extIn out1) =
        wireInQ wmQ (Bits.cast hExtIn extIn) (Bits.cast hOut1 out1))
    (hWireOut : ∀ out1 out2,
      Bits.cast hExtOut (wireExtOut wmP out1 out2) =
        wireExtOut wmQ (Bits.cast hOut1 out1) (Bits.cast hOut2 out2))
    (maxR : Nat)
    (G1 G2 : (Nat → Bits wmP.extNIn) → (Nat → Bits P₁.nOut) → (Nat → Bits P₂.nOut) →
      (Nat → P₁.State) → (Nat → P₂.State) → Nat → Nat → Prop)
    (hStepG1 : ∀ extIn out1 out2 st1 st2,
      P₁.initOk (st1 0) → P₂.initOk (st2 0) →
      (∀ k, extAssume (extIn k) (st1 k, st2 k)) →
      (∀ k, P₁.stepRel (wireInP wmP (extIn k) (out2 k)) (st1 k) (st1 (k + 1)) (out1 k) ∧
            P₂.stepRel (wireInQ wmP (extIn k) (out1 k)) (st2 k) (st2 (k + 1)) (out2 k)) →
      ∀ t r,
        (∀ k < t, G1 extIn out1 out2 st1 st2 k maxR ∧ G2 extIn out1 out2 st1 st2 k maxR) →
        (∀ r' < r, G1 extIn out1 out2 st1 st2 t r' ∧ G2 extIn out1 out2 st1 st2 t r') →
        G1 extIn out1 out2 st1 st2 t r)
    (hStepG2 : ∀ extIn out1 out2 st1 st2,
      P₁.initOk (st1 0) → P₂.initOk (st2 0) →
      (∀ k, extAssume (extIn k) (st1 k, st2 k)) →
      (∀ k, P₁.stepRel (wireInP wmP (extIn k) (out2 k)) (st1 k) (st1 (k + 1)) (out1 k) ∧
            P₂.stepRel (wireInQ wmP (extIn k) (out1 k)) (st2 k) (st2 (k + 1)) (out2 k)) →
      ∀ t r,
        (∀ k < t, G1 extIn out1 out2 st1 st2 k maxR ∧ G2 extIn out1 out2 st1 st2 k maxR) →
        (∀ r' < r, G1 extIn out1 out2 st1 st2 t r' ∧ G2 extIn out1 out2 st1 st2 t r') →
        G2 extIn out1 out2 st1 st2 t r)
    (hDischAss : ∀ extIn out1 out2 st1 st2 t,
      extAssume (extIn t) (st1 t, st2 t) →
      G1 extIn out1 out2 st1 st2 t maxR →
      G2 extIn out1 out2 st1 st2 t maxR →
      P₁.assume (wireInP wmP (extIn t) (out2 t)) (st1 t) ∧
      P₂.assume (wireInQ wmP (extIn t) (out1 t)) (st2 t))
    (hRef1 : AssumedRefines P₁ Q₁ hIn1 hOut1)
    (hRef2 : AssumedRefines P₂ Q₂ hIn2 hOut2) :
    AssumedRefines (par P₁ P₂ wmP ranksP hAcycP extAssume)
      (par Q₁ Q₂ wmQ ranksQ hAcycQ) hExtIn hExtOut := by
  intro trIn trOut trSt ⟨hInit, hStep⟩ hExtAss
  have hWit : ∀ t, ∃ p : Bits P₁.nOut × Bits P₂.nOut,
      P₁.stepRel (wireInP wmP (trIn t) p.2) (trSt t).1 (trSt (t + 1)).1 p.1 ∧
      P₂.stepRel (wireInQ wmP (trIn t) p.1) (trSt t).2 (trSt (t + 1)).2 p.2 ∧
      trOut t = wireExtOut wmP p.1 p.2 := fun t => by
    rcases hStep t with ⟨o1, o2, h1, h2, h3⟩; exact ⟨(o1, o2), h1, h2, h3⟩
  let out1 : Nat → Bits P₁.nOut := fun t => (Classical.choose (hWit t)).1
  let out2 : Nat → Bits P₂.nOut := fun t => (Classical.choose (hWit t)).2
  have hSpec : ∀ t,
      P₁.stepRel (wireInP wmP (trIn t) (out2 t)) (trSt t).1 (trSt (t + 1)).1 (out1 t) ∧
      P₂.stepRel (wireInQ wmP (trIn t) (out1 t)) (trSt t).2 (trSt (t + 1)).2 (out2 t) ∧
      trOut t = wireExtOut wmP (out1 t) (out2 t) := fun t => Classical.choose_spec (hWit t)
  -- Strong induction helper on Nat
  have hStrong : ∀ (P : Nat → Prop), (∀ n, (∀ m < n, P m) → P n) → ∀ n, P n := by
    intro P hStep n
    have hall : ∀ k m, m ≤ k → P m := by
      intro k; induction k with
      | zero => intro m hm; exact hStep m (fun _ hlt => by omega)
      | succ k ih => intro m hm; exact hStep m (fun j hj => ih j (by omega))
    exact hall n n (Nat.le_refl n)
  have hGAll : ∀ t,
      G1 trIn out1 out2 (fun k => (trSt k).1) (fun k => (trSt k).2) t maxR ∧
      G2 trIn out1 out2 (fun k => (trSt k).1) (fun k => (trSt k).2) t maxR := by
    apply hStrong
    intro t ihT
    have hR : ∀ r,
        G1 trIn out1 out2 (fun k => (trSt k).1) (fun k => (trSt k).2) t r ∧
        G2 trIn out1 out2 (fun k => (trSt k).1) (fun k => (trSt k).2) t r := by
      apply hStrong
      intro r ihR
      exact ⟨hStepG1 trIn out1 out2 (fun k => (trSt k).1) (fun k => (trSt k).2)
               hInit.1 hInit.2 hExtAss (fun k => ⟨(hSpec k).1, (hSpec k).2.1⟩) t r ihT ihR,
             hStepG2 trIn out1 out2 (fun k => (trSt k).1) (fun k => (trSt k).2)
               hInit.1 hInit.2 hExtAss (fun k => ⟨(hSpec k).1, (hSpec k).2.1⟩) t r ihT ihR⟩
    exact hR maxR
  have hAssBoth : ∀ t,
      P₁.assume (wireInP wmP (trIn t) (out2 t)) (trSt t).1 ∧
      P₂.assume (wireInQ wmP (trIn t) (out1 t)) (trSt t).2 :=
    fun t => hDischAss trIn out1 out2 (fun k => (trSt k).1) (fun k => (trSt k).2) t
      (hExtAss t) (hGAll t).1 (hGAll t).2
  obtain ⟨trStQ1, hInitQ1, hStepQ1⟩ :=
    hRef1 (fun t => wireInP wmP (trIn t) (out2 t)) out1 (fun t => (trSt t).1)
      ⟨hInit.1, fun t => (hSpec t).1⟩ (fun t => (hAssBoth t).1)
  obtain ⟨trStQ2, hInitQ2, hStepQ2⟩ :=
    hRef2 (fun t => wireInQ wmP (trIn t) (out1 t)) out2 (fun t => (trSt t).2)
      ⟨hInit.2, fun t => (hSpec t).2.1⟩ (fun t => (hAssBoth t).2)
  refine ⟨fun t => (trStQ1 t, trStQ2 t), ⟨hInitQ1, hInitQ2⟩, fun t => ?_⟩
  refine ⟨Bits.cast hOut1 (out1 t), Bits.cast hOut2 (out2 t), ?_, ?_, ?_⟩
  · have h1 := hStepQ1 t; dsimp only at h1 ⊢
    have hw := hWire1 (trIn t) (out2 t); rw [hw] at h1; exact h1
  · have h2 := hStepQ2 t; dsimp only at h2 ⊢
    have hw := hWire2 (trIn t) (out1 t); rw [hw] at h2; exact h2
  · change Bits.cast hExtOut (trOut t) = _
    rw [(hSpec t).2.2, hWireOut]

/-- **Non-Circular Producer-to-Consumer Assume-Guarantee (`par_noncircular_ag`, `<= std3`):**
When `P₁` satisfies `P₁.guarantee` unconditionally (given `extAssume`), and `P₁.guarantee`
discharges `P₂.assume`, lifts `P₁ ⊑ Q₁` and `AssumedRefines P₂ Q₂` to
`AssumedRefines (P₁ ‖ P₂) (Q₁ ‖ Q₂)`. -/
theorem par_noncircular_ag {P₁ P₂ Q₁ Q₂ : RModule}
    (wmP : ParWireMap P₁ P₂) (wmQ : ParWireMap Q₁ Q₂)
    {ranksP ranksQ : Array Nat}
    (hAcycP : checkFieldAcyclic (parInternalEdges P₁ P₂ wmP) ranksP = true)
    (hAcycQ : checkFieldAcyclic (parInternalEdges Q₁ Q₂ wmQ) ranksQ = true)
    (extAssume : Bits wmP.extNIn → P₁.State × P₂.State → Prop)
    (hIn1 : P₁.nIn = Q₁.nIn) (hOut1 : P₁.nOut = Q₁.nOut)
    (hIn2 : P₂.nIn = Q₂.nIn) (hOut2 : P₂.nOut = Q₂.nOut)
    (hExtIn : wmP.extNIn = wmQ.extNIn) (hExtOut : wmP.extNOut = wmQ.extNOut)
    (hWire1 : ∀ extIn out2,
      Bits.cast hIn1 (wireInP wmP extIn out2) =
        wireInP wmQ (Bits.cast hExtIn extIn) (Bits.cast hOut2 out2))
    (hWire2 : ∀ extIn out1,
      Bits.cast hIn2 (wireInQ wmP extIn out1) =
        wireInQ wmQ (Bits.cast hExtIn extIn) (Bits.cast hOut1 out1))
    (hWireOut : ∀ out1 out2,
      Bits.cast hExtOut (wireExtOut wmP out1 out2) =
        wireExtOut wmQ (Bits.cast hOut1 out1) (Bits.cast hOut2 out2))
    (hAss1 : ∀ extIn st1 st2 out2,
      extAssume extIn (st1, st2) → P₁.assume (wireInP wmP extIn out2) st1)
    (hGuar1 : ∀ (extIn : Nat → Bits wmP.extNIn) (out1 : Nat → Bits P₁.nOut)
        (out2 : Nat → Bits P₂.nOut) (st1 : Nat → P₁.State) (_st2 : Nat → P₂.State),
      P₁.initOk (st1 0) →
      (∀ k, P₁.assume (wireInP wmP (extIn k) (out2 k)) (st1 k)) →
      (∀ k, P₁.stepRel (wireInP wmP (extIn k) (out2 k)) (st1 k) (st1 (k + 1)) (out1 k)) →
      ∀ t, P₁.guarantee (wireInP wmP (extIn t) (out2 t)) (st1 t) (out1 t))
    (hDisch2 : ∀ extIn out1 out2 st1 st2,
      extAssume extIn (st1, st2) →
      P₁.guarantee (wireInP wmP extIn out2) st1 out1 →
      P₂.assume (wireInQ wmP extIn out1) st2)
    (hRef1 : AssumedRefines P₁ Q₁ hIn1 hOut1)
    (hRef2 : AssumedRefines P₂ Q₂ hIn2 hOut2) :
    AssumedRefines (par P₁ P₂ wmP ranksP hAcycP extAssume)
      (par Q₁ Q₂ wmQ ranksQ hAcycQ) hExtIn hExtOut := by
  exact par_assume_guarantee wmP wmQ hAcycP hAcycQ extAssume
    hIn1 hOut1 hIn2 hOut2 hExtIn hExtOut hWire1 hWire2 hWireOut 0
    (fun extIn out1 out2 st1 _ t _ =>
      P₁.guarantee (wireInP wmP (extIn t) (out2 t)) (st1 t) (out1 t))
    (fun _ _ _ _ _ _ _ => True)
    (fun extIn out1 out2 st1 st2 hI1 _ hEA hSt t _ _ _ =>
      hGuar1 extIn out1 out2 st1 st2 hI1
        (fun k => hAss1 (extIn k) (st1 k) (st2 k) (out2 k) (hEA k))
        (fun k => (hSt k).1) t)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun extIn out1 out2 st1 st2 t hEA hG1 _ =>
      ⟨hAss1 (extIn t) (st1 t) (st2 t) (out2 t) hEA,
       hDisch2 (extIn t) (out1 t) (out2 t) (st1 t) (st2 t) hEA hG1⟩)
    hRef1 hRef2

end

end RModule

end LeanQbe.T.Examples.Cec.Seq
