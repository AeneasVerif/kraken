/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.StepMiter

/-!
# Core Security Partition, Trace Noninterference & 1-Step Self-Composition (`Cec.Seq.SelfCompCore`)

Foundational pure-Lean security definitions and 1-step reduction theorems over `SeqCircuit`:
- `AgreeOn`, `maskMerge`, `maskOut`: bit-mask projection and merging utilities.
- `SecPartition`: security partition classifying primary inputs (`pubPI`), primary outputs
  (`obsPO`), and state registers (`pubReg`) as public vs secret, with an optional
  public input-validity / operating-mode constraint (`pubAssume`).
- `TraceNonInterference`, `TraceNonInterferenceWithInv`: unbounded cycle-for-cycle
  observation equivalence.
- `selfCompLeft`, `selfCompRight`, `SelfCompStepHolds`, `selfCompStep_with_invariant`,
  `selfCompStep_implies_traceNonInterference`, `aig_selfCompMiter_implies_traceNonInterference`:
  1-step self-composition reduction to `StepMiterHolds`.
- `LeakKind`, `SelfCompLeak`, `LeakOrInvKind`, `SelfCompLeakWithInv`,
  `selfCompStep_cex_implies_leak`: concrete secret-dependent leak witnesses.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

@[expose] public section

/-! ## 1. Bit-Mask Agreement, Security Partition & Trace Noninterference -/

/-- Two `n`-bit vectors agree on all bit positions selected by `mask`. -/
def AgreeOn {n : Nat} (mask : Fin n → Bool) (a b : Bits n) : Prop :=
  ∀ i : Fin n, mask i = true → a i = b i

theorem AgreeOn.refl {n : Nat} (mask : Fin n → Bool) (a : Bits n) :
    AgreeOn mask a a :=
  fun _ _ => rfl

theorem AgreeOn.symm {n : Nat} {mask : Fin n → Bool} {a b : Bits n}
    (h : AgreeOn mask a b) : AgreeOn mask b a :=
  fun i hi => (h i hi).symm

theorem AgreeOn.trans {n : Nat} {mask : Fin n → Bool} {a b c : Bits n}
    (hab : AgreeOn mask a b) (hbc : AgreeOn mask b c) : AgreeOn mask a c :=
  fun i hi => (hab i hi).trans (hbc i hi)

theorem AgreeOn.cast {m n : Nat} (h : m = n) (mask : Fin n → Bool)
    (a b : Bits m) :
    AgreeOn mask (Bits.cast h a) (Bits.cast h b) ↔
      AgreeOn (fun i => mask (i.cast h)) a b := by
  subst h; rfl

/-- Merge two `n`-bit vectors by taking `pubBits` where `mask` is `true` and
`privBits` where `mask` is `false`. -/
def maskMerge {n : Nat} (mask : Fin n → Bool) (pubBits privBits : Bits n) : Bits n :=
  fun i => if mask i then pubBits i else privBits i

theorem maskMerge_agreeOn_left {n : Nat} (mask : Fin n → Bool)
    (pubBits privBits : Bits n) :
    AgreeOn mask pubBits (maskMerge mask pubBits privBits) := by
  intro i hi
  simp [maskMerge, hi]

theorem maskMerge_eq_right_of_agreeOn {n : Nat} {mask : Fin n → Bool}
    {pubBits privBits : Bits n} (h : AgreeOn mask pubBits privBits) :
    maskMerge mask pubBits privBits = privBits := by
  funext i
  dsimp only [maskMerge]
  split
  · next hi => exact h i hi
  · rfl

/-- Zero out output bits not selected by `mask` (used to expose only `obsPO`). -/
def maskOut {n : Nat} (mask : Fin n → Bool) (v : Bits n) : Bits n :=
  fun i => if mask i then v i else false

theorem maskOut_eq_iff {n : Nat} (mask : Fin n → Bool) (a b : Bits n) :
    maskOut mask a = maskOut mask b ↔ AgreeOn mask a b := by
  constructor
  · intro h i hi
    have hiEq := congrFun h i
    simpa [maskOut, hi] using hiEq
  · intro h
    funext i
    dsimp only [maskOut]
    split
    · next hi => exact h i hi
    · rfl

/-- Security partition on a sequential circuit `c`: public vs secret primary inputs
(`pubPI`), observable vs secret primary outputs (`obsPO`), public vs secret state
registers (`pubReg`), and an optional operating-mode / input-validity constraint
(`pubAssume`). -/
structure SecPartition (c : SeqCircuit) where
  pubPI : Fin c.nIn → Bool
  obsPO : Fin c.nOut → Bool
  pubReg : Fin c.nReg → Bool
  pubAssume : Bits c.nIn → Bits c.nReg → Prop := fun _ _ => True

/-- Register correspondence matching public registers 1-to-1 and leaving secret
registers `free`. -/
def SecPartition.regCorr {c : SeqCircuit} (p : SecPartition c) :
    RegCorr c.nReg c.nReg where
  bitMap i := if p.pubReg i then .goldBit i false else .free

@[simp] theorem SecPartition.regCorr_rel {c : SeqCircuit} (p : SecPartition c)
    (s0 s1 : Bits c.nReg) :
    p.regCorr.Rel s0 s1 ↔ AgreeOn p.pubReg s0 s1 := by
  constructor
  · intro h i hi
    have hiRel := h.1 i
    dsimp only [SecPartition.regCorr] at hiRel
    simp only [hi, ↓reduceIte, Bool.bne_false] at hiRel
    exact hiRel.symm
  · intro h
    refine ⟨fun i => ?_, trivial⟩
    dsimp only [SecPartition.regCorr]
    by_cases hi : p.pubReg i = true
    · simp [hi, (h i hi).symm]
    · simp [hi]

/-- Unbounded trace noninterference / constant-time observation equivalence relative
to an invariant `Inv`: any two traces starting from valid initial states agreeing on
`pubReg` (and satisfying `Inv`) and driven by valid input streams agreeing on `pubPI`
at every cycle produce identical `obsPO` outputs at every cycle `t`. -/
def TraceNonInterferenceWithInv (c : SeqCircuit) (p : SecPartition c)
    (Inv : Bits c.nReg → Bits c.nReg → Prop) : Prop :=
  ∀ (s0 s1 : Bits c.nReg),
    c.initOk s0 →
    c.initOk s1 →
    AgreeOn p.pubReg s0 s1 →
    Inv s0 s1 →
    ∀ (tr0 tr1 : Nat → Bits c.nIn),
      (∀ t, AgreeOn p.pubPI (tr0 t) (tr1 t)) →
      (∀ t, c.assume (tr0 t) (stateAt c s0 tr0 t)) →
      (∀ t, c.assume (tr1 t) (stateAt c s1 tr1 t)) →
      (∀ t, p.pubAssume (tr0 t) (stateAt c s0 tr0 t)) →
      (∀ t, p.pubAssume (tr1 t) (stateAt c s1 tr1 t)) →
      ∀ t : Nat, AgreeOn p.obsPO (runTrace c s0 tr0 t).2 (runTrace c s1 tr1 t).2

/-- Unbounded trace noninterference / constant-time observation equivalence for all
initial states agreeing on `pubReg`. -/
def TraceNonInterference (c : SeqCircuit) (p : SecPartition c) : Prop :=
  TraceNonInterferenceWithInv c p (fun _ _ => True)

/-! ## 2. Pure-Lean 1-Step Self-Composition & Reduction to `StepMiterHolds` -/

/-- Extract the first `n`-bit half of a concatenated `(n + n)`-bit vector. -/
def fstHalf {n : Nat} (inp : Bits (n + n)) : Bits n :=
  fun i => inp ⟨i.val, by omega⟩

/-- Extract the second `n`-bit half of a concatenated `(n + n)`-bit vector. -/
def sndHalf {n : Nat} (inp : Bits (n + n)) : Bits n :=
  fun i => inp ⟨n + i.val, by omega⟩

/-- Concatenate two `n`-bit vectors into a `(n + n)`-bit vector. -/
def pairBits {n : Nat} (a b : Bits n) : Bits (n + n) :=
  fun i =>
    if h : i.val < n then a ⟨i.val, h⟩
    else b ⟨i.val - n, by omega⟩

@[simp] theorem fstHalf_pairBits {n : Nat} (a b : Bits n) :
    fstHalf (pairBits a b) = a := by
  funext i
  simp [fstHalf, pairBits, i.isLt]

@[simp] theorem sndHalf_pairBits {n : Nat} (a b : Bits n) :
    sndHalf (pairBits a b) = b := by
  funext i
  dsimp only [sndHalf, pairBits]
  have hge : ¬ (n + i.val < n) := by omega
  simp only [hge, ↓reduceDIte]
  congr 1
  exact Fin.ext (by dsimp; omega)

/-- Left copy in the self-composition circuit pair: consumes the first input half and
exposes only `obsPO` outputs. -/
def selfCompLeft (c : SeqCircuit) (p : SecPartition c) : SeqCircuit where
  nIn := c.nIn + c.nIn
  nOut := c.nOut
  nReg := c.nReg
  initOk := c.initOk
  assume := fun inp st => c.assume (fstHalf inp) st ∧ p.pubAssume (fstHalf inp) st
  nextState := fun inp st => c.nextState (fstHalf inp) st
  outFn := fun inp st => maskOut p.obsPO (c.outFn (fstHalf inp) st)

/-- Right copy in the self-composition circuit pair: shares `pubPI` from the first
input half, takes independent secret inputs from the second input half, and exposes
only `obsPO` outputs. -/
def selfCompRight (c : SeqCircuit) (p : SecPartition c) : SeqCircuit where
  nIn := c.nIn + c.nIn
  nOut := c.nOut
  nReg := c.nReg
  initOk := c.initOk
  assume := fun inp st =>
    let inp1 := maskMerge p.pubPI (fstHalf inp) (sndHalf inp)
    c.assume inp1 st ∧ p.pubAssume inp1 st
  nextState := fun inp st =>
    c.nextState (maskMerge p.pubPI (fstHalf inp) (sndHalf inp)) st
  outFn := fun inp st =>
    maskOut p.obsPO (c.outFn (maskMerge p.pubPI (fstHalf inp) (sndHalf inp)) st)

/-- 1-step self-composition condition on `(c, p)` with inductive state invariant
`Inv`: any two states agreeing on `pubReg` (and satisfying `Inv`) and any two assumed
inputs agreeing on `pubPI` produce identical `obsPO` outputs, next states agreeing on
`pubReg`, and preserve `Inv`. -/
def SelfCompStepHolds (c : SeqCircuit) (p : SecPartition c)
    (Inv : Bits c.nReg → Bits c.nReg → Prop := fun _ _ => True) : Prop :=
  ∀ (inp0 inp1 : Bits c.nIn) (s0 s1 : Bits c.nReg),
    AgreeOn p.pubPI inp0 inp1 →
    AgreeOn p.pubReg s0 s1 →
    c.assume inp0 s0 →
    c.assume inp1 s1 →
    p.pubAssume inp0 s0 →
    p.pubAssume inp1 s1 →
    Inv s0 s1 →
    AgreeOn p.obsPO (c.outFn inp0 s0) (c.outFn inp1 s1) ∧
    AgreeOn p.pubReg (c.nextState inp0 s0) (c.nextState inp1 s1) ∧
    Inv (c.nextState inp0 s0) (c.nextState inp1 s1)

theorem selfCompStepHolds_iff_stepMiterHolds (c : SeqCircuit) (p : SecPartition c)
    (Inv : Bits c.nReg → Bits c.nReg → Prop) :
    SelfCompStepHolds c p Inv ↔
      StepMiterHolds (selfCompLeft c p) (selfCompRight c p) rfl rfl p.regCorr.Rel Inv := by
  constructor
  · intro h inp s0 s1 _ hAL hAR hR hInv
    have hAgreeIn : AgreeOn p.pubPI (fstHalf inp)
        (maskMerge p.pubPI (fstHalf inp) (sndHalf inp)) :=
      maskMerge_agreeOn_left p.pubPI (fstHalf inp) (sndHalf inp)
    have hAgreeReg : AgreeOn p.pubReg s0 s1 := (p.regCorr_rel s0 s1).mp hR
    have hs := h (fstHalf inp) (maskMerge p.pubPI (fstHalf inp) (sndHalf inp)) s0 s1
      hAgreeIn hAgreeReg hAL.1 hAR.1 hAL.2 hAR.2 hInv
    refine ⟨?_, ?_, hs.2.2⟩
    · dsimp only [selfCompLeft, selfCompRight, Bits.cast_rfl]
      exact ((maskOut_eq_iff p.obsPO _ _).mpr hs.1).symm
    · exact (p.regCorr_rel _ _).mpr hs.2.1
  · intro h inp0 inp1 s0 s1 hPI hReg hA0 hA1 hP0 hP1 hInv
    have hm := h (pairBits inp0 inp1) s0 s1
      (by simp [selfCompLeft, hA0, hP0])
      (by
        dsimp only [selfCompRight]
        change c.assume (maskMerge p.pubPI (fstHalf (pairBits inp0 inp1))
          (sndHalf (pairBits inp0 inp1))) s1 ∧
          p.pubAssume (maskMerge p.pubPI (fstHalf (pairBits inp0 inp1))
            (sndHalf (pairBits inp0 inp1))) s1
        rw [fstHalf_pairBits, sndHalf_pairBits, maskMerge_eq_right_of_agreeOn hPI]
        exact ⟨hA1, hP1⟩)
      ((p.regCorr_rel s0 s1).mpr hReg)
      hInv
    refine ⟨?_, ?_, ?_⟩
    · have hOut : maskOut p.obsPO (c.outFn inp1 s1) =
          maskOut p.obsPO (c.outFn inp0 s0) := by
        have h1 := hm.1
        change Bits.cast (rfl : c.nOut = c.nOut)
          (maskOut p.obsPO (c.outFn (maskMerge p.pubPI (fstHalf (pairBits inp0 inp1))
            (sndHalf (pairBits inp0 inp1))) s1)) =
          maskOut p.obsPO (c.outFn (fstHalf (pairBits inp0 inp1)) s0) at h1
        simpa [Bits.cast_rfl, maskMerge_eq_right_of_agreeOn hPI] using h1
      exact (maskOut_eq_iff p.obsPO _ _).mp hOut.symm
    · have hNext : p.regCorr.Rel (c.nextState inp0 s0) (c.nextState inp1 s1) := by
        have h2 := hm.2.1
        change p.regCorr.Rel (c.nextState (fstHalf (pairBits inp0 inp1)) s0)
          (c.nextState (maskMerge p.pubPI (fstHalf (pairBits inp0 inp1))
            (sndHalf (pairBits inp0 inp1))) s1) at h2
        simpa [maskMerge_eq_right_of_agreeOn hPI] using h2
      exact (p.regCorr_rel _ _).mp hNext
    · have h3 := hm.2.2
      change Inv (c.nextState (fstHalf (pairBits inp0 inp1)) s0)
        (c.nextState (maskMerge p.pubPI (fstHalf (pairBits inp0 inp1))
          (sndHalf (pairBits inp0 inp1))) s1) at h3
      simpa [maskMerge_eq_right_of_agreeOn hPI] using h3

private theorem stateAt_selfCompLeft {c : SeqCircuit} {p : SecPartition c}
    (s0 : Bits c.nReg) (tr0 tr1 : Nat → Bits c.nIn) (t : Nat) :
    stateAt (selfCompLeft c p) s0 (fun k => pairBits (tr0 k) (tr1 k)) t =
      stateAt c s0 tr0 t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [stateAt_succ]
    change c.nextState (fstHalf (pairBits (tr0 k) (tr1 k)))
      (stateAt (selfCompLeft c p) s0 (fun j => pairBits (tr0 j) (tr1 j)) k) =
      c.nextState (tr0 k) (stateAt c s0 tr0 k)
    rw [fstHalf_pairBits, ih]

private theorem stateAt_selfCompRight {c : SeqCircuit} {p : SecPartition c}
    (s1 : Bits c.nReg) (tr0 tr1 : Nat → Bits c.nIn)
    (hPI : ∀ t, AgreeOn p.pubPI (tr0 t) (tr1 t)) (t : Nat) :
    stateAt (selfCompRight c p) s1 (fun k => pairBits (tr0 k) (tr1 k)) t =
      stateAt c s1 tr1 t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [stateAt_succ]
    change c.nextState (maskMerge p.pubPI (fstHalf (pairBits (tr0 k) (tr1 k)))
      (sndHalf (pairBits (tr0 k) (tr1 k))))
      (stateAt (selfCompRight c p) s1 (fun j => pairBits (tr0 j) (tr1 j)) k) =
      c.nextState (tr1 k) (stateAt c s1 tr1 k)
    rw [fstHalf_pairBits, sndHalf_pairBits, maskMerge_eq_right_of_agreeOn (hPI k), ih]

/-- 1-step self-composition with inductive invariant `Inv` implies unbounded
`TraceNonInterferenceWithInv`. -/
theorem selfCompStep_with_invariant {c : SeqCircuit} {p : SecPartition c}
    (Inv : Bits c.nReg → Bits c.nReg → Prop)
    (hstep : SelfCompStepHolds c p Inv) :
    TraceNonInterferenceWithInv c p Inv := by
  intro s0 s1 hI0 hI1 hReg0 hInv0 tr0 tr1 hPI hA0 hA1 hP0 hP1 t
  have hMiter : StepMiterHolds (selfCompLeft c p) (selfCompRight c p)
      rfl rfl p.regCorr.Rel Inv :=
    (selfCompStepHolds_iff_stepMiterHolds c p Inv).mp hstep
  have hTrace := stepMiter_implies_traceEquiv (gold := selfCompLeft c p)
    (impl := selfCompRight c p) p.regCorr Inv hMiter
  let trPair : Nat → Bits (c.nIn + c.nIn) := fun k => pairBits (tr0 k) (tr1 k)
  have hAssL : ∀ k, (selfCompLeft c p).assume (trPair k)
      (stateAt (selfCompLeft c p) s0 trPair k) := by
    intro k
    change c.assume (fstHalf (pairBits (tr0 k) (tr1 k)))
        (stateAt (selfCompLeft c p) s0 trPair k) ∧
      p.pubAssume (fstHalf (pairBits (tr0 k) (tr1 k)))
        (stateAt (selfCompLeft c p) s0 trPair k)
    rw [fstHalf_pairBits, stateAt_selfCompLeft]
    exact ⟨hA0 k, hP0 k⟩
  have hAssR : ∀ k, (selfCompRight c p).assume (Bits.cast (Eq.symm rfl) (trPair k))
      (stateAt (selfCompRight c p) s1 (fun j => Bits.cast (Eq.symm rfl) (trPair j)) k) := by
    intro k
    change c.assume (maskMerge p.pubPI (fstHalf (pairBits (tr0 k) (tr1 k)))
        (sndHalf (pairBits (tr0 k) (tr1 k))))
        (stateAt (selfCompRight c p) s1 trPair k) ∧
      p.pubAssume (maskMerge p.pubPI (fstHalf (pairBits (tr0 k) (tr1 k)))
        (sndHalf (pairBits (tr0 k) (tr1 k))))
        (stateAt (selfCompRight c p) s1 trPair k)
    rw [fstHalf_pairBits, sndHalf_pairBits, maskMerge_eq_right_of_agreeOn (hPI k),
      stateAt_selfCompRight s1 tr0 tr1 hPI k]
    exact ⟨hA1 k, hP1 k⟩
  have hEq := hTrace s0 s1 hI0 hI1 ⟨(p.regCorr_rel s0 s1).mpr hReg0, hInv0⟩ trPair
    hAssL hAssR t
  have hOutEq : maskOut p.obsPO (runTrace c s1 tr1 t).2 =
      maskOut p.obsPO (runTrace c s0 tr0 t).2 := by
    have hL : (runTrace (selfCompLeft c p) s0 trPair t).2 =
        maskOut p.obsPO (runTrace c s0 tr0 t).2 := by
      change maskOut p.obsPO (c.outFn (fstHalf (pairBits (tr0 t) (tr1 t)))
        (stateAt (selfCompLeft c p) s0 trPair t)) = _
      rw [fstHalf_pairBits, stateAt_selfCompLeft]
      rfl
    have hR : (runTrace (selfCompRight c p) s1
        (fun j => Bits.cast (Eq.symm rfl) (trPair j)) t).2 =
        maskOut p.obsPO (runTrace c s1 tr1 t).2 := by
      change maskOut p.obsPO (c.outFn (maskMerge p.pubPI (fstHalf (pairBits (tr0 t) (tr1 t)))
        (sndHalf (pairBits (tr0 t) (tr1 t))))
        (stateAt (selfCompRight c p) s1 trPair t)) = _
      rw [fstHalf_pairBits, sndHalf_pairBits, maskMerge_eq_right_of_agreeOn (hPI t),
        stateAt_selfCompRight s1 tr0 tr1 hPI t]
      rfl
    rw [← hL, ← hR]
    exact hEq
  exact (maskOut_eq_iff p.obsPO _ _).mp hOutEq.symm

/-- 1-step self-composition implies unbounded `TraceNonInterference`. -/
theorem selfCompStep_implies_traceNonInterference {c : SeqCircuit} {p : SecPartition c}
    (hstep : SelfCompStepHolds c p (fun _ _ => True)) :
    TraceNonInterference c p :=
  selfCompStep_with_invariant (fun _ _ => True) hstep

/-- Bridge from any external `AigStepMiter` over `(selfCompLeft c p, selfCompRight c p)`
to unbounded `TraceNonInterferenceWithInv`. -/
theorem aig_selfCompMiter_implies_traceNonInterference {c : SeqCircuit} {p : SecPartition c}
    (Inv : Bits c.nReg → Bits c.nReg → Prop) {m : CecMiter}
    (haig : AigStepMiter (selfCompLeft c p) (selfCompRight c p) rfl rfl p.regCorr Inv m)
    (hm : MiterEquiv m) :
    TraceNonInterferenceWithInv c p Inv :=
  selfCompStep_with_invariant Inv
    ((selfCompStepHolds_iff_stepMiterHolds c p Inv).mpr (aig_stepMiter_sound haig hm))

/-! ## 3. Leak Witnesses -/

/-- Classification of a 1-step security leak between two public-agreeing executions. -/
inductive LeakKind (c : SeqCircuit) (p : SecPartition c)
    (inp0 inp1 : Bits c.nIn) (s0 s1 : Bits c.nReg) : Prop where
  | obsOut (j : Fin c.nOut) (hObs : p.obsPO j = true)
      (hDiff : c.outFn inp0 s0 j ≠ c.outFn inp1 s1 j)
  | pubNextReg (i : Fin c.nReg) (hPub : p.pubReg i = true)
      (hDiff : c.nextState inp0 s0 i ≠ c.nextState inp1 s1 i)

/-- Concrete secret-dependent 1-step leak witness on observable outputs or public state. -/
structure SelfCompLeak (c : SeqCircuit) (p : SecPartition c)
    (Inv : Bits c.nReg → Bits c.nReg → Prop := fun _ _ => True) : Type where
  inp0 : Bits c.nIn
  inp1 : Bits c.nIn
  s0 : Bits c.nReg
  s1 : Bits c.nReg
  pubPI_agree : AgreeOn p.pubPI inp0 inp1
  pubReg_agree : AgreeOn p.pubReg s0 s1
  assume0 : c.assume inp0 s0
  assume1 : c.assume inp1 s1
  pubAssume0 : p.pubAssume inp0 s0
  pubAssume1 : p.pubAssume inp1 s1
  inv_holds : Inv s0 s1
  leak : LeakKind c p inp0 inp1 s0 s1

/-- Extended leak/invariant-violation witness when an inductive invariant is checked
jointly as an extra compare point. -/
inductive LeakOrInvKind (c : SeqCircuit) (p : SecPartition c)
    (Inv : Bits c.nReg → Bits c.nReg → Prop)
    (inp0 inp1 : Bits c.nIn) (s0 s1 : Bits c.nReg) : Prop where
  | leak (lk : LeakKind c p inp0 inp1 s0 s1)
  | invViolated (hNotInv : ¬ Inv (c.nextState inp0 s0) (c.nextState inp1 s1))

/-- Concrete witness of either a secret-dependent leak or an inductive invariant failure. -/
structure SelfCompLeakWithInv (c : SeqCircuit) (p : SecPartition c)
    (Inv : Bits c.nReg → Bits c.nReg → Prop) : Type where
  inp0 : Bits c.nIn
  inp1 : Bits c.nIn
  s0 : Bits c.nReg
  s1 : Bits c.nReg
  pubPI_agree : AgreeOn p.pubPI inp0 inp1
  pubReg_agree : AgreeOn p.pubReg s0 s1
  assume0 : c.assume inp0 s0
  assume1 : c.assume inp1 s1
  pubAssume0 : p.pubAssume inp0 s0
  pubAssume1 : p.pubAssume inp1 s1
  inv_holds : Inv s0 s1
  kind : LeakOrInvKind c p Inv inp0 inp1 s0 s1

/-- Failure of `SelfCompStepHolds` yields a concrete `SelfCompLeak` witness. -/
theorem selfCompStep_cex_implies_leak {c : SeqCircuit} {p : SecPartition c}
    (hnot : ¬ SelfCompStepHolds c p (fun _ _ => True)) :
    Nonempty (SelfCompLeak c p (fun _ _ => True)) := by
  apply Classical.byContradiction
  intro hno
  apply hnot
  intro inp0 inp1 s0 s1 hPI hReg hA0 hA1 hP0 hP1 _
  refine ⟨?_, ?_, trivial⟩
  · intro j hObs
    apply Classical.byContradiction
    intro hDiff
    exact hno ⟨⟨inp0, inp1, s0, s1, hPI, hReg, hA0, hA1, hP0, hP1, trivial,
      .obsOut j hObs hDiff⟩⟩
  · intro i hPub
    apply Classical.byContradiction
    intro hDiff
    exact hno ⟨⟨inp0, inp1, s0, s1, hPI, hReg, hA0, hA1, hP0, hP1, trivial,
      .pubNextReg i hPub hDiff⟩⟩

end

end LeanQbe.T.Examples.Cec.Seq
