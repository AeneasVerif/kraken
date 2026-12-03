/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.StepMiter
public import LeanQbe.T.Examples.Cec.Seq.Compose
public import LeanQbe.T.Examples.Cec.Seq.TernaryLogic

/-!
# Pure-Lean Dual-Rail Ternary-X (`0/1/X`) Step-Miter & Refinement (`Cec.Seq.TernaryX`)

General-purpose sequential equivalence and refinement theory with explicit `X` (don't-care /
unknown) semantics built on `Cec.Seq.TernaryLogic`:
- `TernaryCircuit` (with explicit `nX` unknown sources, synchronous/gated reset, clock enable,
  and input/state assumptions), monotonicity across clock steps (`TernaryCircuit.mono_trace`),
  and embedding `SeqCircuit.toTernary`.
- Dual-rail step-miter reduction (`DualRailStepMiterHolds`, `MiterChecksDefPair`,
  `DualRailAigStepMiter`) reducing ternary refinement to standard 2-valued `MiterEquiv`.
- Main theorems (`0 sorry`, `<= std3`):
  - `dualRail_stepMiter_implies_ternaryRefines`: 2-valued `MiterEquiv` implies unbounded
    multi-cycle `TernaryTraceRefines`.
  - `dualRail_cex_implies_notRefines` / `dualRail_cex_implies_witness`: counterexample
    soundness producing a genuine definite-value (`def_spec = true`, `val_spec ≠ val_impl`)
    violation witness.
  - `ternaryRefines_compose`: hierarchical / compositional lift for acyclic `TriHierSystem`
    against `HierSystem` (plus compatibility bridge `compose_equiv_lifts_to_ternaryRefines`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

@[expose] public section

/-! ## 1. Ternary Sequential Circuit Model & Trace Monotonicity -/

/-- General 3-valued sequential circuit supporting optional RTL `x` sources (`nX`), reset
(`rstFn`, `rstVal`), clock enable (`clkEnFn`), and input/state assumptions. -/
structure TernaryCircuit where
  nIn : Nat
  nOut : Nat
  nReg : Nat
  nX : Nat := 0
  initOk : TriBits nReg → Prop := fun _ => True
  assume : TriBits nIn → TriBits nReg → Prop := fun _ _ => True
  clkEnFn : TriBits nIn → TriBits nReg → Tri := fun _ _ => .true
  rstFn : TriBits nIn → TriBits nReg → Tri := fun _ _ => .false
  rstVal : TriBits nReg := fun _ => .x
  nextLogic : TriBits nIn → TriBits nReg → TriBits nX → TriBits nReg
  outLogic : TriBits nIn → TriBits nReg → TriBits nX → TriBits nOut

namespace TernaryCircuit

/-- Effective next-state function folding in reset (`rstFn`, `rstVal`), clock enable (`clkEnFn`),
and unknown internal `x` sources (`TriBits.allX nX`). -/
def nextState (c : TernaryCircuit) (inp : TriBits c.nIn) (st : TriBits c.nReg) :
    TriBits c.nReg :=
  fun i =>
    triMux (c.rstFn inp st) (c.rstVal i)
      (triMux (c.clkEnFn inp st) (c.nextLogic inp st (TriBits.allX c.nX) i) (st i))

/-- Effective combinational output function with internal `x` sources evaluated at `.x`. -/
def outFn (c : TernaryCircuit) (inp : TriBits c.nIn) (st : TriBits c.nReg) :
    TriBits c.nOut :=
  c.outLogic inp st (TriBits.allX c.nX)

/-- Register state of `c` at cycle `t` starting from `s0` under ternary input trace `tr`. -/
def stateAt (c : TernaryCircuit) (s0 : TriBits c.nReg) (tr : Nat → TriBits c.nIn) :
    Nat → TriBits c.nReg
  | 0 => s0
  | t + 1 => c.nextState (tr t) (stateAt c s0 tr t)

@[simp] theorem stateAt_zero (c : TernaryCircuit) (s0 : TriBits c.nReg)
    (tr : Nat → TriBits c.nIn) :
    c.stateAt s0 tr 0 = s0 := rfl

@[simp] theorem stateAt_succ (c : TernaryCircuit) (s0 : TriBits c.nReg)
    (tr : Nat → TriBits c.nIn) (t : Nat) :
    c.stateAt s0 tr (t + 1) = c.nextState (tr t) (c.stateAt s0 tr t) := rfl

/-- Multi-cycle ternary trace execution returning `(state, outputs)` at cycle `t`. -/
def runTrace (c : TernaryCircuit) (s0 : TriBits c.nReg) (tr : Nat → TriBits c.nIn) (t : Nat) :
    TriBits c.nReg × TriBits c.nOut :=
  let st := c.stateAt s0 tr t
  (st, c.outFn (tr t) st)

@[simp] theorem runTrace_fst (c : TernaryCircuit) (s0 : TriBits c.nReg)
    (tr : Nat → TriBits c.nIn) (t : Nat) :
    (c.runTrace s0 tr t).1 = c.stateAt s0 tr t := rfl

@[simp] theorem runTrace_snd (c : TernaryCircuit) (s0 : TriBits c.nReg)
    (tr : Nat → TriBits c.nIn) (t : Nat) :
    (c.runTrace s0 tr t).2 = c.outFn (tr t) (c.stateAt s0 tr t) := rfl

/-- Monotonicity predicate for a `TernaryCircuit`'s combinational blocks under `VecTriRefines`. -/
structure Mono (c : TernaryCircuit) : Prop where
  clkEn_mono : ∀ {inp₁ inp₂ st₁ st₂},
    VecTriRefines inp₁ inp₂ → VecTriRefines st₁ st₂ →
    TriRefines (c.clkEnFn inp₁ st₁) (c.clkEnFn inp₂ st₂)
  rst_mono : ∀ {inp₁ inp₂ st₁ st₂},
    VecTriRefines inp₁ inp₂ → VecTriRefines st₁ st₂ →
    TriRefines (c.rstFn inp₁ st₁) (c.rstFn inp₂ st₂)
  next_mono : ∀ {inp₁ inp₂ st₁ st₂ x₁ x₂},
    VecTriRefines inp₁ inp₂ → VecTriRefines st₁ st₂ → VecTriRefines x₁ x₂ →
    VecTriRefines (c.nextLogic inp₁ st₁ x₁) (c.nextLogic inp₂ st₂ x₂)
  out_mono : ∀ {inp₁ inp₂ st₁ st₂ x₁ x₂},
    VecTriRefines inp₁ inp₂ → VecTriRefines st₁ st₂ → VecTriRefines x₁ x₂ →
    VecTriRefines (c.outLogic inp₁ st₁ x₁) (c.outLogic inp₂ st₂ x₂)

theorem mono_step {c : TernaryCircuit} (hm : c.Mono)
    {inp₁ inp₂ : TriBits c.nIn} {st₁ st₂ : TriBits c.nReg}
    (hi : VecTriRefines inp₁ inp₂) (hs : VecTriRefines st₁ st₂) :
    VecTriRefines (c.nextState inp₁ st₁) (c.nextState inp₂ st₂) ∧
    VecTriRefines (c.outFn inp₁ st₁) (c.outFn inp₂ st₂) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact triMux_mono (hm.rst_mono hi hs) (triRefines_refl _)
      (triMux_mono (hm.clkEn_mono hi hs)
        (hm.next_mono hi hs (vecTriRefines_refl _) i) (hs i))
  · exact hm.out_mono hi hs (vecTriRefines_refl _) j

/-- Monotonicity preservation across all clock steps `t : Nat`. -/
theorem mono_trace {c : TernaryCircuit} (hm : c.Mono)
    {s₁ s₂ : TriBits c.nReg} (hs0 : VecTriRefines s₁ s₂)
    {tr₁ tr₂ : Nat → TriBits c.nIn} (htr : ∀ t, VecTriRefines (tr₁ t) (tr₂ t)) :
    ∀ t : Nat,
      VecTriRefines (c.stateAt s₁ tr₁ t) (c.stateAt s₂ tr₂ t) ∧
      VecTriRefines (c.runTrace s₁ tr₁ t).2 (c.runTrace s₂ tr₂ t).2 := by
  have hst : ∀ t : Nat, VecTriRefines (c.stateAt s₁ tr₁ t) (c.stateAt s₂ tr₂ t) := by
    intro t
    induction t with
    | zero => exact hs0
    | succ k ih => exact (mono_step hm (htr k) ih).1
  intro t
  exact ⟨hst t, (mono_step hm (htr t) (hst t)).2⟩

/-- Build a `TernaryCircuit` directly from well-formed AIGs for `nextLogic` and `outLogic`
(evaluated with Kleene `aigEvalLitTri`). Atoms `1..nIn` are primary inputs,
`nIn+1..nIn+nReg` are state registers, and `nIn+nReg+1..nIn+nReg+nX` are `x` sources. -/
def ofAig (nIn nOut nReg nX : Nat) (g : Aig)
    (nextLits : Fin nReg → UInt32) (outLits : Fin nOut → UInt32)
    (initOk : TriBits nReg → Prop := fun _ => True)
    (assume : TriBits nIn → TriBits nReg → Prop := fun _ _ => True) : TernaryCircuit where
  nIn := nIn
  nOut := nOut
  nReg := nReg
  nX := nX
  initOk := initOk
  assume := assume
  nextLogic := fun inp st xSrc i =>
    let ρ : Nat → Tri := fun k =>
      if h1 : 1 ≤ k ∧ k ≤ nIn then inp ⟨k - 1, by omega⟩
      else if h2 : nIn + 1 ≤ k ∧ k ≤ nIn + nReg then st ⟨k - (nIn + 1), by omega⟩
      else if h3 : nIn + nReg + 1 ≤ k ∧ k ≤ nIn + nReg + nX then
        xSrc ⟨k - (nIn + nReg + 1), by omega⟩
      else .false
    aigEvalLitTri g ρ (nextLits i)
  outLogic := fun inp st xSrc j =>
    let ρ : Nat → Tri := fun k =>
      if h1 : 1 ≤ k ∧ k ≤ nIn then inp ⟨k - 1, by omega⟩
      else if h2 : nIn + 1 ≤ k ∧ k ≤ nIn + nReg then st ⟨k - (nIn + 1), by omega⟩
      else if h3 : nIn + nReg + 1 ≤ k ∧ k ≤ nIn + nReg + nX then
        xSrc ⟨k - (nIn + nReg + 1), by omega⟩
      else .false
    aigEvalLitTri g ρ (outLits j)

theorem ofAig_mono (nIn nOut nReg nX : Nat) (g : Aig)
    (nextLits : Fin nReg → UInt32) (outLits : Fin nOut → UInt32)
    (initOk : TriBits nReg → Prop) (assume : TriBits nIn → TriBits nReg → Prop) :
    (ofAig nIn nOut nReg nX g nextLits outLits initOk assume).Mono := by
  refine ⟨fun _ _ => triRefines_refl _, fun _ _ => triRefines_refl _, ?_, ?_⟩
  · intro inp₁ inp₂ st₁ st₂ x₁ x₂ hi hs hx i
    apply aigEvalLitTri_mono
    intro k
    split
    · exact hi _
    · split
      · exact hs _
      · split
        · exact hx _
        · exact triRefines_refl _
  · intro inp₁ inp₂ st₁ st₂ x₁ x₂ hi hs hx j
    apply aigEvalLitTri_mono
    intro k
    split
    · exact hi _
    · split
      · exact hs _
      · split
        · exact hx _
        · exact triRefines_refl _

end TernaryCircuit

def allDef {n : Nat} (v : TriBits n) : Bool :=
  !(List.finRange n).any (fun k => v k == .x)

theorem allDef_ofBits {n : Nat} (b : Bits n) :
    allDef (TriBits.ofBits b) = true := by
  simp only [allDef, Bool.not_eq_true', List.any_eq_false]
  intro k _
  cases h : b k <;> simp [TriBits.ofBits, h]

def toBitsUnsafe {n : Nat} (v : TriBits n) : Bits n :=
  fun k => match v k with | .true => true | _ => false

theorem toBitsUnsafe_ofBits {n : Nat} (b : Bits n) :
    toBitsUnsafe (TriBits.ofBits b) = b := by
  funext k
  cases h : b k <;> simp [toBitsUnsafe, TriBits.ofBits, h]

/-- Embed a 2-valued `SeqCircuit` as a `TernaryCircuit` with `nX = 0`. -/
def SeqCircuit.toTernary (c : SeqCircuit) : TernaryCircuit where
  nIn := c.nIn
  nOut := c.nOut
  nReg := c.nReg
  nX := 0
  initOk := fun st => ∃ s : Bits c.nReg, st = TriBits.ofBits s ∧ c.initOk s
  assume := fun inp st =>
    ∃ (ib : Bits c.nIn) (sb : Bits c.nReg),
      inp = TriBits.ofBits ib ∧ st = TriBits.ofBits sb ∧ c.assume ib sb
  nextLogic := fun inp st _ i =>
    if allDef inp && allDef st then
      Tri.ofBool (c.nextState (toBitsUnsafe inp) (toBitsUnsafe st) i)
    else .x
  outLogic := fun inp st _ j =>
    if allDef inp && allDef st then
      Tri.ofBool (c.outFn (toBitsUnsafe inp) (toBitsUnsafe st) j)
    else .x

theorem SeqCircuit.toTernary_nextState (c : SeqCircuit) (inp : Bits c.nIn) (st : Bits c.nReg) :
    c.toTernary.nextState (TriBits.ofBits inp) (TriBits.ofBits st) =
      TriBits.ofBits (c.nextState inp st) := by
  funext i
  simp only [TernaryCircuit.nextState, SeqCircuit.toTernary, triMux_false, triMux_true,
    allDef_ofBits, Bool.and_self, ↓reduceIte, toBitsUnsafe_ofBits]
  rfl

theorem SeqCircuit.toTernary_outFn (c : SeqCircuit) (inp : Bits c.nIn) (st : Bits c.nReg) :
    c.toTernary.outFn (TriBits.ofBits inp) (TriBits.ofBits st) =
      TriBits.ofBits (c.outFn inp st) := by
  funext j
  simp only [TernaryCircuit.outFn, SeqCircuit.toTernary,
    allDef_ofBits, Bool.and_self, ↓reduceIte, toBitsUnsafe_ofBits]
  rfl

theorem SeqCircuit.toTernary_stateAt (c : SeqCircuit) (s0 : Bits c.nReg) (tr : Nat → Bits c.nIn)
    (t : Nat) :
    c.toTernary.stateAt (TriBits.ofBits s0) (fun k => TriBits.ofBits (tr k)) t =
      TriBits.ofBits (stateAt c s0 tr t) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [TernaryCircuit.stateAt_succ, stateAt_succ, ih]
    exact c.toTernary_nextState (tr k) (stateAt c s0 tr k)

/-! ## 2. Ternary Refinement & Dual-Rail Step-Miter Theorems -/

namespace RegCorr

/-- Bitwise ternary-to-2-valued register correspondence: each mapped implementation register
bit must refine the corresponding (possibly inverted) ternary specification register bit. -/
def TriRel {nRegSpec nRegImpl : Nat} (rc : RegCorr nRegSpec nRegImpl)
    (sS : TriBits nRegSpec) (sI : Bits nRegImpl) : Prop :=
  ∀ i : Fin nRegImpl,
    match rc.bitMap i with
    | .goldBit idx inv => Refines (if inv then triNot (sS idx) else sS idx) (sI i)
    | .constVal val => sI i = val
    | .free => True

theorem triRel_ofBits_iff {nRegSpec nRegImpl : Nat} (rc : RegCorr nRegSpec nRegImpl)
    (sG : Bits nRegSpec) (sI : Bits nRegImpl)
    (hInv : rc.stateInv sG sI) :
    rc.TriRel (TriBits.ofBits sG) sI ↔ rc.Rel sG sI := by
  constructor
  · intro h
    refine ⟨fun i => ?_, hInv⟩
    have hi := h i
    cases hm : rc.bitMap i with
    | free => trivial
    | constVal v => simpa [hm] using hi
    | goldBit idx inv =>
      simp only [hm] at hi
      cases inv <;> simp at hi <;> simpa using hi
  · intro h i
    have hi := h.1 i
    cases hm : rc.bitMap i with
    | free => trivial
    | constVal v => simpa [hm] using hi
    | goldBit idx inv =>
      simp only [hm] at hi ⊢
      cases inv <;> simp [hi]

end RegCorr

/-- Multi-cycle ternary refinement: starting from any related initial states and under any
refining input traces satisfying `spec.assume` and `impl.assume`, every cycle's implementation
output refines the 3-valued specification output. -/
def TernaryTraceRefines (spec : TernaryCircuit) (impl : SeqCircuit)
    (hIn : impl.nIn = spec.nIn) (hOut : impl.nOut = spec.nOut)
    (R0 : TriBits spec.nReg → Bits impl.nReg → Prop) : Prop :=
  ∀ (sS0 : TriBits spec.nReg) (sI0 : Bits impl.nReg),
    spec.initOk sS0 →
    impl.initOk sI0 →
    R0 sS0 sI0 →
    ∀ (trS : Nat → TriBits spec.nIn) (trI : Nat → Bits impl.nIn),
      (∀ t, VecRefines (trS t) (Bits.cast hIn (trI t))) →
      (∀ t, spec.assume (trS t) (spec.stateAt sS0 trS t)) →
      (∀ t, impl.assume (trI t) (stateAt impl sI0 trI t)) →
      ∀ t : Nat,
        VecRefines (spec.runTrace sS0 trS t).2 (Bits.cast hOut (runTrace impl sI0 trI t).2)

/-- Specialization of `TernaryTraceRefines` to shared 2-valued primary input traces. -/
theorem ternaryTraceRefines_twoValuedInputs {spec : TernaryCircuit} {impl : SeqCircuit}
    {hIn : impl.nIn = spec.nIn} {hOut : impl.nOut = spec.nOut}
    {R0 : TriBits spec.nReg → Bits impl.nReg → Prop}
    (href : TernaryTraceRefines spec impl hIn hOut R0)
    {sS0 : TriBits spec.nReg} {sI0 : Bits impl.nReg}
    (hInitS : spec.initOk sS0) (hInitI : impl.initOk sI0) (hR0 : R0 sS0 sI0)
    (tr : Nat → Bits spec.nIn)
    (hAssS : ∀ t, spec.assume (TriBits.ofBits (tr t))
      (spec.stateAt sS0 (fun k => TriBits.ofBits (tr k)) t))
    (hAssI : ∀ t, impl.assume (Bits.cast hIn.symm (tr t))
      (stateAt impl sI0 (fun k => Bits.cast hIn.symm (tr k)) t))
    (t : Nat) :
    VecRefines (spec.runTrace sS0 (fun k => TriBits.ofBits (tr k)) t).2
      (Bits.cast hOut (runTrace impl sI0 (fun k => Bits.cast hIn.symm (tr k)) t).2) := by
  refine href sS0 sI0 hInitS hInitI hR0 (fun k => TriBits.ofBits (tr k))
    (fun k => Bits.cast hIn.symm (tr k)) ?_ hAssS hAssI t
  intro k i
  simp [TriBits.ofBits]

/-- 1-step combinational dual-rail step-miter condition between a 3-valued `spec` and a
2-valued `impl` relative to state relation `R` and inductive invariant `Inv`. -/
def DualRailStepMiterHolds (spec : TernaryCircuit) (impl : SeqCircuit)
    (hIn : impl.nIn = spec.nIn) (hOut : impl.nOut = spec.nOut)
    (R Inv : TriBits spec.nReg → Bits impl.nReg → Prop) : Prop :=
  ∀ (inpS : TriBits spec.nIn) (inpI : Bits impl.nIn)
    (sS : TriBits spec.nReg) (sI : Bits impl.nReg),
    VecRefines inpS (Bits.cast hIn inpI) →
    spec.assume inpS sS →
    impl.assume inpI sI →
    R sS sI →
    Inv sS sI →
    VecRefines (spec.outFn inpS sS) (Bits.cast hOut (impl.outFn inpI sI)) ∧
    R (spec.nextState inpS sS) (impl.nextState inpI sI) ∧
    Inv (spec.nextState inpS sS) (impl.nextState inpI sI)

/-- Inductive preservation of `R` and `Inv` across clock steps under `DualRailStepMiterHolds`. -/
theorem dualRail_simStep_state_inv {spec : TernaryCircuit} {impl : SeqCircuit}
    {hIn : impl.nIn = spec.nIn} {hOut : impl.nOut = spec.nOut}
    {R Inv : TriBits spec.nReg → Bits impl.nReg → Prop}
    (hstep : DualRailStepMiterHolds spec impl hIn hOut R Inv)
    {sS0 : TriBits spec.nReg} {sI0 : Bits impl.nReg}
    (hR0 : R sS0 sI0) (hInv0 : Inv sS0 sI0)
    (trS : Nat → TriBits spec.nIn) (trI : Nat → Bits impl.nIn)
    (htr : ∀ t, VecRefines (trS t) (Bits.cast hIn (trI t)))
    (hAssS : ∀ t, spec.assume (trS t) (spec.stateAt sS0 trS t))
    (hAssI : ∀ t, impl.assume (trI t) (stateAt impl sI0 trI t)) :
    ∀ t : Nat,
      R (spec.stateAt sS0 trS t) (stateAt impl sI0 trI t) ∧
      Inv (spec.stateAt sS0 trS t) (stateAt impl sI0 trI t) := by
  intro t
  induction t with
  | zero => exact ⟨hR0, hInv0⟩
  | succ k ih =>
    have hk := hstep (trS k) (trI k) (spec.stateAt sS0 trS k) (stateAt impl sI0 trI k)
      (htr k) (hAssS k) (hAssI k) ih.1 ih.2
    exact ⟨hk.2.1, hk.2.2⟩

/-- 1-step dual-rail simulation implies multi-cycle `TernaryTraceRefines`. -/
theorem dualRail_simStep_implies_ternaryRefines {spec : TernaryCircuit} {impl : SeqCircuit}
    {hIn : impl.nIn = spec.nIn} {hOut : impl.nOut = spec.nOut}
    {R Inv : TriBits spec.nReg → Bits impl.nReg → Prop}
    (hstep : DualRailStepMiterHolds spec impl hIn hOut R Inv) :
    TernaryTraceRefines spec impl hIn hOut (fun sS sI => R sS sI ∧ Inv sS sI) := by
  intro sS0 sI0 _ _ hRI0 trS trI htr hAssS hAssI t
  have hst := dualRail_simStep_state_inv hstep hRI0.1 hRI0.2 trS trI htr hAssS hAssI t
  have hk := hstep (trS t) (trI t) (spec.stateAt sS0 trS t) (stateAt impl sI0 trI t)
    (htr t) (hAssS t) (hAssI t) hst.1 hst.2
  simpa [TernaryCircuit.runTrace, runTrace] using hk.1

/-! ### 2.1 Dual-Rail AIG Miter Compare Points & `MiterEquiv` Bridge -/

/-- Witness that 2-valued AIG miter `m` checks `(guardLit && defLit) → (lhs = rhs)`:
covers syntactic equality, constant-false `defLit` (don't-care), constant-true `defLit`
(standard `MiterChecksPair`), explicit AND gate `(guardLit, defLit)`, or any semantically
equivalent combined guard literal `effGuard`. -/
inductive MiterChecksDefPair (m : CecMiter) (guardLit defLit lhs rhs : UInt32) : Prop where
  | refl (h : lhs = rhs)
  | constFalseDef (h : defLit = 0)
  | constTrueDef (h : defLit = 1) (hchk : MiterChecksPair m guardLit lhs rhs)
  | andGuard (effGuard : UInt32) (iG : Nat) (hiG : iG < m.orig.nodes.size)
      (hG : m.orig.nodes[iG] = (guardLit, defLit))
      (hLitG : (effGuard >>> 1).toNat = m.orig.A + 1 + iG ∧ (effGuard &&& 1) = 0)
      (hchk : MiterChecksPair m effGuard lhs rhs)
  | semantic (effGuard : UInt32)
      (heff : ∀ ρ, m.orig.evalLit ρ effGuard =
        (m.orig.evalLit ρ guardLit && m.orig.evalLit ρ defLit))
      (hchk : MiterChecksPair m effGuard lhs rhs)

private theorem evalLit_of_gate_conj_t {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool)
    {i : Nat} {lit a b : UInt32} (hi : i < g.nodes.size)
    (hg : g.nodes[i] = (a, b))
    (hlit : (lit >>> 1).toNat = g.A + 1 + i ∧ (lit &&& 1) = 0) :
    g.evalLit ρ lit = (g.evalLit ρ a && g.evalLit ρ b) := by
  unfold Aig.evalLit
  rw [hlit.1, hlit.2]
  have hgate := Aig.evalNode_gate hwf ρ hi
  rw [hg] at hgate
  simp [hgate]
  rfl

/-- Soundness of `MiterChecksDefPair`: under `MiterEquiv m`, whenever `guardLit` and `defLit`
both hold, `lhs` and `rhs` evaluate identically. -/
theorem miterChecksDefPair_sound {m : CecMiter} (hwf : m.orig.Wf) (hm : MiterEquiv m)
    {guardLit defLit lhs rhs : UInt32} (hchk : MiterChecksDefPair m guardLit defLit lhs rhs)
    {ρ : Nat → Bool} (hguard : m.orig.evalLit ρ guardLit = true)
    (hdef : m.orig.evalLit ρ defLit = true) :
    m.orig.evalLit ρ lhs = m.orig.evalLit ρ rhs := by
  cases hchk with
  | refl h => subst h; rfl
  | constFalseDef h => subst h; simp at hdef
  | constTrueDef _ hsub => exact miterChecksPair_sound hwf hm hsub hguard
  | andGuard effGuard iG hiG hG hLitG hsub =>
    have heff : m.orig.evalLit ρ effGuard = true := by
      rw [evalLit_of_gate_conj_t hwf ρ hiG hG hLitG, hguard, hdef]; rfl
    exact miterChecksPair_sound hwf hm hsub heff
  | semantic effGuard heff hsub =>
    have hge : m.orig.evalLit ρ effGuard = true := by rw [heff, hguard, hdef]; rfl
    exact miterChecksPair_sound hwf hm hsub hge

/-- Specification linking a 2-valued combinational dual-rail AIG miter `m : CecMiter` (as
checked by the verified combinational CEC kernel) to a 3-valued `spec : TernaryCircuit` and
2-valued `impl : SeqCircuit` under register correspondence `rc` and invariant `Inv`. -/
structure DualRailAigStepMiter (spec : TernaryCircuit) (impl : SeqCircuit)
    (hIn : impl.nIn = spec.nIn) (hOut : impl.nOut = spec.nOut)
    (rc : RegCorr spec.nReg impl.nReg)
    (Inv : TriBits spec.nReg → Bits impl.nReg → Prop)
    (m : CecMiter) : Type where
  origWf : m.orig.Wf
  guardLit : UInt32
  specOutValLits : Fin spec.nOut → UInt32
  specOutDefLits : Fin spec.nOut → UInt32
  implOutLits : Fin impl.nOut → UInt32
  specNextValLits : Fin spec.nReg → UInt32
  specNextDefLits : Fin spec.nReg → UInt32
  implNextLits : Fin impl.nReg → UInt32
  invNextLit : UInt32
  encodeEnv :
    TriBits spec.nIn → Bits impl.nIn → TriBits spec.nReg → Bits impl.nReg → Nat → Bool
  guard_ok : ∀ inpS inpI sS sI,
    VecRefines inpS (Bits.cast hIn inpI) →
    spec.assume inpS sS → impl.assume inpI sI →
    rc.TriRel sS sI → Inv sS sI →
    m.orig.evalLit (encodeEnv inpS inpI sS sI) guardLit = true
  specOut_ok : ∀ inpS inpI sS sI j,
    VecRefines inpS (Bits.cast hIn inpI) →
    spec.assume inpS sS → impl.assume inpI sI →
    rc.TriRel sS sI → Inv sS sI →
    (evalDrPair m.orig (encodeEnv inpS inpI sS sI)
      (specOutValLits j, specOutDefLits j)).decode = spec.outFn inpS sS j
  implOut_ok : ∀ inpS inpI sS sI j,
    VecRefines inpS (Bits.cast hIn inpI) →
    spec.assume inpS sS → impl.assume inpI sI →
    rc.TriRel sS sI → Inv sS sI →
    m.orig.evalLit (encodeEnv inpS inpI sS sI) (implOutLits j) = impl.outFn inpI sI j
  specNext_ok : ∀ inpS inpI sS sI i,
    VecRefines inpS (Bits.cast hIn inpI) →
    spec.assume inpS sS → impl.assume inpI sI →
    rc.TriRel sS sI → Inv sS sI →
    (evalDrPair m.orig (encodeEnv inpS inpI sS sI)
      (specNextValLits i, specNextDefLits i)).decode = spec.nextState inpS sS i
  implNext_ok : ∀ inpS inpI sS sI i,
    VecRefines inpS (Bits.cast hIn inpI) →
    spec.assume inpS sS → impl.assume inpI sI →
    rc.TriRel sS sI → Inv sS sI →
    m.orig.evalLit (encodeEnv inpS inpI sS sI) (implNextLits i) = impl.nextState inpI sI i
  invNext_ok : ∀ inpS inpI sS sI,
    VecRefines inpS (Bits.cast hIn inpI) →
    spec.assume inpS sS → impl.assume inpI sI →
    rc.TriRel sS sI → Inv sS sI →
    m.orig.evalLit (encodeEnv inpS inpI sS sI) invNextLit = true →
    Inv (spec.nextState inpS sS) (impl.nextState inpI sI)
  out_pairs : ∀ j : Fin spec.nOut,
    MiterChecksDefPair m guardLit (specOutDefLits j)
      (specOutValLits j) (implOutLits (j.cast hOut.symm))
  reg_pairs : ∀ i : Fin impl.nReg,
    match rc.bitMap i with
    | .goldBit idx inv =>
      MiterChecksDefPair m guardLit (specNextDefLits idx)
        (if inv then specNextValLits idx ^^^ 1 else specNextValLits idx) (implNextLits i)
    | .constVal val =>
      MiterChecksPair m guardLit (if val then 1 else 0) (implNextLits i)
    | .free => True
  inv_pair : MiterChecksPair m guardLit invNextLit 1

/-- Any 2-valued combinational `MiterEquiv m` satisfying `DualRailAigStepMiter` discharges
`DualRailStepMiterHolds spec impl`. -/
theorem dualRail_stepMiter_sound {spec : TernaryCircuit} {impl : SeqCircuit}
    {hIn : impl.nIn = spec.nIn} {hOut : impl.nOut = spec.nOut}
    {rc : RegCorr spec.nReg impl.nReg}
    {Inv : TriBits spec.nReg → Bits impl.nReg → Prop}
    {m : CecMiter}
    (hdr : DualRailAigStepMiter spec impl hIn hOut rc Inv m)
    (hm : MiterEquiv m) :
    DualRailStepMiterHolds spec impl hIn hOut rc.TriRel Inv := by
  intro inpS inpI sS sI hInR hAS hAI hR hInv
  have hguard := hdr.guard_ok inpS inpI sS sI hInR hAS hAI hR hInv
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hsp := hdr.specOut_ok inpS inpI sS sI j hInR hAS hAI hR hInv
    have him := hdr.implOut_ok inpS inpI sS sI (j.cast hOut.symm) hInR hAS hAI hR hInv
    rw [← hsp]
    by_cases hdef : m.orig.evalLit (hdr.encodeEnv inpS inpI sS sI) (hdr.specOutDefLits j) = true
    · have heq := miterChecksDefPair_sound hdr.origWf hm (hdr.out_pairs j) hguard hdef
      simp only [evalDrPair, DualRail.decode, hdef, ↓reduceIte, refines_ofBool, Bits.cast]
      rw [heq, him]
    · have hdf : m.orig.evalLit (hdr.encodeEnv inpS inpI sS sI) (hdr.specOutDefLits j) = false :=
        Bool.eq_false_iff.mpr hdef
      simp [evalDrPair, DualRail.decode, hdf]
  · intro i
    have hreg := hdr.reg_pairs i
    cases hbm : rc.bitMap i with
    | free => trivial
    | constVal val =>
      rw [hbm] at hreg
      dsimp only
      have heq := miterChecksPair_sound hdr.origWf hm hreg hguard
      rw [hdr.implNext_ok inpS inpI sS sI i hInR hAS hAI hR hInv] at heq
      cases val <;> simp at heq <;> exact heq
    | goldBit idx inv =>
      rw [hbm] at hreg
      dsimp only
      have hsp := hdr.specNext_ok inpS inpI sS sI idx hInR hAS hAI hR hInv
      have him := hdr.implNext_ok inpS inpI sS sI i hInR hAS hAI hR hInv
      rw [← hsp]
      by_cases hdef : m.orig.evalLit (hdr.encodeEnv inpS inpI sS sI)
          (hdr.specNextDefLits idx) = true
      · have heq := miterChecksDefPair_sound hdr.origWf hm hreg hguard hdef
        rw [him] at heq
        cases inv
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢
          simp only [evalDrPair, DualRail.decode, hdef, ↓reduceIte, refines_ofBool]
          exact heq.symm
        · simp only [↓reduceIte, Aig.evalLit_xor_one] at heq ⊢
          simp only [evalDrPair, DualRail.decode, hdef, ↓reduceIte, triNot_ofBool, refines_ofBool]
          exact heq.symm
      · have hdf : m.orig.evalLit (hdr.encodeEnv inpS inpI sS sI)
            (hdr.specNextDefLits idx) = false := Bool.eq_false_iff.mpr hdef
        cases inv <;> simp [evalDrPair, DualRail.decode, hdf]
  · have heq := miterChecksPair_sound hdr.origWf hm hdr.inv_pair hguard
    rw [Aig.evalLit_one] at heq
    exact hdr.invNext_ok inpS inpI sS sI hInR hAS hAI hR hInv heq

/-- Main end-to-end theorem: if the 2-valued dual-rail step-miter `m` is a tautology
(`MiterEquiv m`), then the 2-valued implementation refines the 3-valued specification on every
trace from any matching initial state. -/
theorem dualRail_stepMiter_implies_ternaryRefines {spec : TernaryCircuit} {impl : SeqCircuit}
    {hIn : impl.nIn = spec.nIn} {hOut : impl.nOut = spec.nOut}
    (rc : RegCorr spec.nReg impl.nReg)
    (Inv : TriBits spec.nReg → Bits impl.nReg → Prop)
    {m : CecMiter}
    (hdr : DualRailAigStepMiter spec impl hIn hOut rc Inv m)
    (hm : MiterEquiv m) :
    TernaryTraceRefines spec impl hIn hOut (fun sS sI => rc.TriRel sS sI ∧ Inv sS sI) :=
  dualRail_simStep_implies_ternaryRefines (dualRail_stepMiter_sound hdr hm)

/-! ### 2.2 Counterexample Soundness (`dualRail_cex_implies_notRefines`) -/

/-- Semantic meaning of a 2-valued counterexample on a dual-rail step-miter: distinguishes a
genuine definite-value violation on a primary output, mapped next-state, or inductive
invariant. -/
def DualRailCexWitness (spec : TernaryCircuit) (impl : SeqCircuit)
    (hIn : impl.nIn = spec.nIn) (hOut : impl.nOut = spec.nOut)
    (rc : RegCorr spec.nReg impl.nReg)
    (Inv : TriBits spec.nReg → Bits impl.nReg → Prop) : Prop :=
  ∃ (inpS : TriBits spec.nIn) (inpI : Bits impl.nIn)
    (sS : TriBits spec.nReg) (sI : Bits impl.nReg),
    VecRefines inpS (Bits.cast hIn inpI) ∧
    spec.assume inpS sS ∧ impl.assume inpI sI ∧
    rc.TriRel sS sI ∧ Inv sS sI ∧
    ((∃ j : Fin spec.nOut, ∃ b : Bool,
        spec.outFn inpS sS j = Tri.ofBool b ∧ impl.outFn inpI sI (j.cast hOut.symm) ≠ b) ∨
     (∃ i : Fin impl.nReg,
        match rc.bitMap i with
        | .goldBit idx inv => ∃ b : Bool,
            spec.nextState inpS sS idx = Tri.ofBool b ∧
            impl.nextState inpI sI i ≠ (b ^^ inv)
        | .constVal val => impl.nextState inpI sI i ≠ val
        | .free => False) ∨
     ¬ Inv (spec.nextState inpS sS) (impl.nextState inpI sI))

/-- Reverse decoding contract allowing any 2-valued `MiterCounterexample m ρ` to be mapped
back to a concrete ternary-vs-2-valued input/state violation witness. -/
structure DualRailCexBridge (spec : TernaryCircuit) (impl : SeqCircuit)
    (hIn : impl.nIn = spec.nIn) (hOut : impl.nOut = spec.nOut)
    (rc : RegCorr spec.nReg impl.nReg)
    (Inv : TriBits spec.nReg → Bits impl.nReg → Prop)
    (m : CecMiter) : Type where
  guardLit : UInt32
  specOutValLits : Fin spec.nOut → UInt32
  specOutDefLits : Fin spec.nOut → UInt32
  implOutLits : Fin impl.nOut → UInt32
  specNextValLits : Fin spec.nReg → UInt32
  specNextDefLits : Fin spec.nReg → UInt32
  implNextLits : Fin impl.nReg → UInt32
  invNextLit : UInt32
  decodeEnv : (Nat → Bool) →
    TriBits spec.nIn × Bits impl.nIn × TriBits spec.nReg × Bits impl.nReg
  guard_implies_valid : ∀ ρ,
    m.orig.evalLit ρ guardLit = true →
    let d := decodeEnv ρ
    VecRefines d.1 (Bits.cast hIn d.2.1) ∧
    spec.assume d.1 d.2.2.1 ∧ impl.assume d.2.1 d.2.2.2 ∧
    rc.TriRel d.2.2.1 d.2.2.2 ∧ Inv d.2.2.1 d.2.2.2
  decode_out_ok : ∀ ρ j,
    m.orig.evalLit ρ guardLit = true →
    let d := decodeEnv ρ
    (evalDrPair m.orig ρ (specOutValLits j, specOutDefLits j)).decode =
      spec.outFn d.1 d.2.2.1 j ∧
    m.orig.evalLit ρ (implOutLits (j.cast hOut.symm)) =
      impl.outFn d.2.1 d.2.2.2 (j.cast hOut.symm)
  decode_specNext_ok : ∀ ρ idx,
    m.orig.evalLit ρ guardLit = true →
    let d := decodeEnv ρ
    (evalDrPair m.orig ρ (specNextValLits idx, specNextDefLits idx)).decode =
      spec.nextState d.1 d.2.2.1 idx
  decode_implNext_ok : ∀ ρ i,
    m.orig.evalLit ρ guardLit = true →
    let d := decodeEnv ρ
    m.orig.evalLit ρ (implNextLits i) = impl.nextState d.2.1 d.2.2.2 i
  decode_inv_ok : ∀ ρ,
    m.orig.evalLit ρ guardLit = true →
    let d := decodeEnv ρ
    m.orig.evalLit ρ invNextLit = false →
    ¬ Inv (spec.nextState d.1 d.2.2.1) (impl.nextState d.2.1 d.2.2.2)
  outs_sound : ∀ ρ p, p ∈ m.outs →
    m.orig.evalLit ρ p.1 ≠ m.orig.evalLit ρ p.2 →
    m.orig.evalLit ρ guardLit = true ∧
    ((∃ j : Fin spec.nOut,
        m.orig.evalLit ρ (specOutDefLits j) = true ∧
        m.orig.evalLit ρ (specOutValLits j) ≠
          m.orig.evalLit ρ (implOutLits (j.cast hOut.symm))) ∨
     (∃ i : Fin impl.nReg,
        match rc.bitMap i with
        | .goldBit idx inv =>
          m.orig.evalLit ρ (specNextDefLits idx) = true ∧
          (m.orig.evalLit ρ (specNextValLits idx) ^^ inv) ≠
            m.orig.evalLit ρ (implNextLits i)
        | .constVal val => m.orig.evalLit ρ (implNextLits i) ≠ val
        | .free => False) ∨
     m.orig.evalLit ρ invNextLit = false)

/-- Counterexample soundness: any 2-valued `MiterCounterexample m ρ` yields a concrete
definite-value (`def_spec = true`, `val_spec ≠ val_impl`) violation witness. -/
theorem dualRail_cex_implies_witness {spec : TernaryCircuit} {impl : SeqCircuit}
    {hIn : impl.nIn = spec.nIn} {hOut : impl.nOut = spec.nOut}
    {rc : RegCorr spec.nReg impl.nReg}
    {Inv : TriBits spec.nReg → Bits impl.nReg → Prop}
    {m : CecMiter}
    (hbr : DualRailCexBridge spec impl hIn hOut rc Inv m)
    {ρ : Nat → Bool} (hcex : MiterCounterexample m ρ) :
    DualRailCexWitness spec impl hIn hOut rc Inv := by
  rcases hcex with ⟨p, hpm, hdiff⟩
  rcases hbr.outs_sound ρ p hpm hdiff with ⟨hguard, hdisj⟩
  have hval := hbr.guard_implies_valid ρ hguard
  let d := hbr.decodeEnv ρ
  refine ⟨d.1, d.2.1, d.2.2.1, d.2.2.2, hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1,
    hval.2.2.2.2, ?_⟩
  rcases hdisj with ⟨j, hdef, hne⟩ | ⟨i, hreg⟩ | hinv
  · left
    have hdo := hbr.decode_out_ok ρ j hguard
    refine ⟨j, m.orig.evalLit ρ (hbr.specOutValLits j), ?_, ?_⟩
    · have hs := hdo.1
      simp only [evalDrPair, DualRail.decode, hdef, ↓reduceIte] at hs
      exact hs.symm
    · rw [← hdo.2]; exact hne.symm
  · right; left
    refine ⟨i, ?_⟩
    cases hbm : rc.bitMap i with
    | free => simp [hbm] at hreg
    | constVal val =>
      simp only [hbm] at hreg ⊢
      rw [← hbr.decode_implNext_ok ρ i hguard]
      exact hreg
    | goldBit idx inv =>
      simp only [hbm] at hreg ⊢
      have hs := hbr.decode_specNext_ok ρ idx hguard
      have hi := hbr.decode_implNext_ok ρ i hguard
      refine ⟨m.orig.evalLit ρ (hbr.specNextValLits idx), ?_, ?_⟩
      · simp only [evalDrPair, DualRail.decode, hreg.1, ↓reduceIte] at hs
        exact hs.symm
      · rw [← hi]; exact hreg.2.symm
  · right; right
    exact hbr.decode_inv_ok ρ hguard hinv

/-- Any `DualRailCexWitness` refutes `DualRailStepMiterHolds`. -/
theorem dualRail_witness_refutes_stepMiter {spec : TernaryCircuit} {impl : SeqCircuit}
    {hIn : impl.nIn = spec.nIn} {hOut : impl.nOut = spec.nOut}
    {rc : RegCorr spec.nReg impl.nReg}
    {Inv : TriBits spec.nReg → Bits impl.nReg → Prop}
    (hw : DualRailCexWitness spec impl hIn hOut rc Inv) :
    ¬ DualRailStepMiterHolds spec impl hIn hOut rc.TriRel Inv := by
  intro hstep
  rcases hw with ⟨inpS, inpI, sS, sI, hInR, hAS, hAI, hR, hInv, hbad⟩
  have hok := hstep inpS inpI sS sI hInR hAS hAI hR hInv
  rcases hbad with ⟨j, b, hsp, hne⟩ | ⟨i, hreg⟩ | hnoinv
  · have hr := hok.1 j
    rw [hsp, refines_ofBool] at hr
    exact hne (by simpa [Bits.cast] using hr)
  · have hr := hok.2.1 i
    cases hbm : rc.bitMap i with
    | free => simp [hbm] at hreg
    | constVal val =>
      simp only [hbm] at hreg hr
      exact hreg hr
    | goldBit idx inv =>
      simp only [hbm] at hreg hr
      rcases hreg with ⟨b, hsp, hne⟩
      rw [hsp] at hr
      cases inv <;> simp_all
  · exact hnoinv hok.2.2

/-- Counterexample soundness: `MiterNonEquiv m` refutes `DualRailStepMiterHolds` (witnessing
a genuine definite-value violation). -/
theorem dualRail_cex_implies_notRefines {spec : TernaryCircuit} {impl : SeqCircuit}
    {hIn : impl.nIn = spec.nIn} {hOut : impl.nOut = spec.nOut}
    {rc : RegCorr spec.nReg impl.nReg}
    {Inv : TriBits spec.nReg → Bits impl.nReg → Prop}
    {m : CecMiter}
    (hbr : DualRailCexBridge spec impl hIn hOut rc Inv m)
    (hnoneq : MiterNonEquiv m) :
    ¬ DualRailStepMiterHolds spec impl hIn hOut rc.TriRel Inv := by
  rcases hnoneq with ⟨ρ, hcex⟩
  exact dualRail_witness_refutes_stepMiter (dualRail_cex_implies_witness hbr hcex)

/-- Trace refutation: if a counterexample witnesses a primary-output violation on a reachable
step from valid initial states, then `TernaryTraceRefines` is false. -/
theorem dualRail_outCex_implies_notTraceRefines {spec : TernaryCircuit} {impl : SeqCircuit}
    {hIn : impl.nIn = spec.nIn} {hOut : impl.nOut = spec.nOut}
    {R0 : TriBits spec.nReg → Bits impl.nReg → Prop}
    {sS0 : TriBits spec.nReg} {sI0 : Bits impl.nReg}
    (hInitS : spec.initOk sS0) (hInitI : impl.initOk sI0) (hR0 : R0 sS0 sI0)
    (trS : Nat → TriBits spec.nIn) (trI : Nat → Bits impl.nIn)
    (htr : ∀ t, VecRefines (trS t) (Bits.cast hIn (trI t)))
    (hAssS : ∀ t, spec.assume (trS t) (spec.stateAt sS0 trS t))
    (hAssI : ∀ t, impl.assume (trI t) (stateAt impl sI0 trI t))
    (t : Nat) (j : Fin spec.nOut) (b : Bool)
    (hsp : (spec.runTrace sS0 trS t).2 j = Tri.ofBool b)
    (hne : Bits.cast hOut (runTrace impl sI0 trI t).2 j ≠ b) :
    ¬ TernaryTraceRefines spec impl hIn hOut R0 := by
  intro href
  have hr := href sS0 sI0 hInitS hInitI hR0 trS trI htr hAssS hAssI t j
  rw [hsp, refines_ofBool] at hr
  exact hne hr

/-! ## 3. Hierarchical & Compositional Lift (`ternaryRefines_compose`) -/

/-- Top-level ternary glue circuit parameterized by `k` blackbox submodule slots. -/
structure TriGlueCircuit (k : Nat) (ifaces : Fin k → BlackboxIface) where
  nIn : Nat
  nOut : Nat
  nReg : Nat
  nX : Nat := 0
  initOk : TriBits nReg → Prop := fun _ => True
  assume : TriBits nIn → TriBits nReg → Prop := fun _ _ => True
  clkEnFn : TriBits nIn → TriBits nReg → Tri := fun _ _ => .true
  rstFn : TriBits nIn → TriBits nReg → Tri := fun _ _ => .false
  rstVal : TriBits nReg := fun _ => .x
  nextLogic : TriBits nIn → TriBits nReg → ((s : Fin k) → TriBits (ifaces s).nOut) →
    TriBits nX → TriBits nReg
  outLogic : TriBits nIn → TriBits nReg → ((s : Fin k) → TriBits (ifaces s).nOut) →
    TriBits nX → TriBits nOut
  subInLogic : TriBits nIn → TriBits nReg → ((s : Fin k) → TriBits (ifaces s).nOut) →
    TriBits nX → (s : Fin k) → TriBits (ifaces s).nIn

namespace TriGlueCircuit

/-- Effective glue next-state function folding in reset, clock enable, and `x` sources. -/
def nextState {k : Nat} {ifaces : Fin k → BlackboxIface}
    (g : TriGlueCircuit k ifaces) (inp : TriBits g.nIn) (gSt : TriBits g.nReg)
    (subOut : (s : Fin k) → TriBits (ifaces s).nOut) : TriBits g.nReg :=
  fun i =>
    triMux (g.rstFn inp gSt) (g.rstVal i)
      (triMux (g.clkEnFn inp gSt)
        (g.nextLogic inp gSt subOut (TriBits.allX g.nX) i) (gSt i))

/-- Effective glue primary-output function with `x` sources evaluated at `.x`. -/
def outFn {k : Nat} {ifaces : Fin k → BlackboxIface}
    (g : TriGlueCircuit k ifaces) (inp : TriBits g.nIn) (gSt : TriBits g.nReg)
    (subOut : (s : Fin k) → TriBits (ifaces s).nOut) : TriBits g.nOut :=
  g.outLogic inp gSt subOut (TriBits.allX g.nX)

/-- Effective glue submodule-input function with `x` sources evaluated at `.x`. -/
def subInFn {k : Nat} {ifaces : Fin k → BlackboxIface}
    (g : TriGlueCircuit k ifaces) (inp : TriBits g.nIn) (gSt : TriBits g.nReg)
    (subOut : (s : Fin k) → TriBits (ifaces s).nOut) (s : Fin k) : TriBits (ifaces s).nIn :=
  g.subInLogic inp gSt subOut (TriBits.allX g.nX) s

end TriGlueCircuit

/-- Soundness of a submodule dependency matrix `dep` on a `TernaryCircuit`. -/
def TriRespectsOutDeps (c : TernaryCircuit) {iface : BlackboxIface}
    (hIn : c.nIn = iface.nIn) (hOut : c.nOut = iface.nOut)
    (dep : Fin iface.nOut → Fin iface.nIn → Bool) : Prop :=
  ∀ (j : Fin iface.nOut) (inp1 inp2 : TriBits iface.nIn) (st : TriBits c.nReg),
    (∀ i, dep j i = true → inp1 i = inp2 i) →
    c.outFn (TriBits.cast hIn.symm inp1) st (j.cast hOut.symm) =
      c.outFn (TriBits.cast hIn.symm inp2) st (j.cast hOut.symm)

/-- Soundness of a glue dependency matrix `dep` on a `TriGlueCircuit`. -/
def TriRespectsGlueDeps {k : Nat} {ifaces : Fin k → BlackboxIface}
    (glue : TriGlueCircuit k ifaces) (dep : GlueDepFn k ifaces) : Prop :=
  ∀ s' i inp gSt out1 out2,
    (∀ s j, dep s' i s j = true → out1 s j = out2 s j) →
    glue.subInFn inp gSt out1 s' i = glue.subInFn inp gSt out2 s' i

/-- Complete ternary hierarchical sequential system combining a ternary glue circuit,
`k` ternary submodule specs, and an acyclic port dependency graph. -/
structure TriHierSystem (k : Nat) (ifaces : Fin k → BlackboxIface) where
  glue : TriGlueCircuit k ifaces
  subs : (s : Fin k) → TernaryCircuit
  subInOk : ∀ s, (subs s).nIn = (ifaces s).nIn
  subOutOk : ∀ s, (subs s).nOut = (ifaces s).nOut
  subDep : SubDepFn k ifaces
  glueDep : GlueDepFn k ifaces
  rank : Port k ifaces → Nat
  acyclic : PortAcyclic subDep glueDep rank
  subRespects : ∀ s, TriRespectsOutDeps (subs s) (subInOk s) (subOutOk s) (subDep s)
  glueRespects : TriRespectsGlueDeps glue glueDep

private theorem tri_strong_nat_ind (P : Nat → Prop)
    (h : ∀ n, (∀ m < n, P m) → P n) (n : Nat) : P n := by
  have hall : ∀ k m, m ≤ k → P m := by
    intro k
    induction k with
    | zero => intro m hm; exact h m (fun _ hlt => by omega)
    | succ k ih => intro m hm; exact h m (fun j hj => ih j (by omega))
  exact hall n n (Nat.le_refl n)

/-- Evaluate a single port of `sys : TriHierSystem` in one combinational step by well-founded
recursion on `sys.rank`. -/
def evalTriPort {k : Nat} {ifaces : Fin k → BlackboxIface} (sys : TriHierSystem k ifaces)
    (inp : TriBits sys.glue.nIn) (gSt : TriBits sys.glue.nReg)
    (subSt : (s : Fin k) → TriBits (sys.subs s).nReg)
    (p : Port k ifaces) : Tri :=
  match p with
  | .subIn s' i =>
    let subOutPrev : (s : Fin k) → TriBits (ifaces s).nOut := fun s j =>
      if _h : sys.glueDep s' i s j = true then
        evalTriPort sys inp gSt subSt (.subOut s j)
      else
        .x
    sys.glue.subInFn inp gSt subOutPrev s' i
  | .subOut s j =>
    let subInPrev : TriBits (ifaces s).nIn := fun i =>
      if _h : sys.subDep s j i = true then
        evalTriPort sys inp gSt subSt (.subIn s i)
      else
        .x
    (sys.subs s).outFn (TriBits.cast (sys.subInOk s).symm subInPrev) (subSt s)
      (j.cast (sys.subOutOk s).symm)
termination_by sys.rank p
decreasing_by
  · exact sys.acyclic (.subOut _ _) (.subIn _ _) (.glue (by assumption))
  · exact sys.acyclic (.subIn _ _) (.subOut _ _) (.sub (by assumption))

/-- Ternary submodule input port values induced by `evalTriPort`. -/
def triSysSubIn {k : Nat} {ifaces : Fin k → BlackboxIface} (sys : TriHierSystem k ifaces)
    (inp : TriBits sys.glue.nIn) (gSt : TriBits sys.glue.nReg)
    (subSt : (s : Fin k) → TriBits (sys.subs s).nReg)
    (s : Fin k) : TriBits (ifaces s).nIn :=
  fun i => evalTriPort sys inp gSt subSt (.subIn s i)

/-- Ternary submodule output port values induced by `evalTriPort`. -/
def triSysSubOut {k : Nat} {ifaces : Fin k → BlackboxIface} (sys : TriHierSystem k ifaces)
    (inp : TriBits sys.glue.nIn) (gSt : TriBits sys.glue.nReg)
    (subSt : (s : Fin k) → TriBits (sys.subs s).nReg)
    (s : Fin k) : TriBits (ifaces s).nOut :=
  fun j => evalTriPort sys inp gSt subSt (.subOut s j)

/-- Fixpoint equation for `triSysSubIn`. -/
theorem triSysSubIn_eq {k : Nat} {ifaces : Fin k → BlackboxIface} (sys : TriHierSystem k ifaces)
    (inp : TriBits sys.glue.nIn) (gSt : TriBits sys.glue.nReg)
    (subSt : (s : Fin k) → TriBits (sys.subs s).nReg) (s' : Fin k) (i : Fin (ifaces s').nIn) :
    triSysSubIn sys inp gSt subSt s' i =
      sys.glue.subInFn inp gSt (triSysSubOut sys inp gSt subSt) s' i := by
  unfold triSysSubIn
  conv => lhs; unfold evalTriPort
  dsimp only
  apply sys.glueRespects
  intro s j hj
  simp [triSysSubOut, hj]

/-- Fixpoint equation for `triSysSubOut`. -/
theorem triSysSubOut_eq {k : Nat} {ifaces : Fin k → BlackboxIface} (sys : TriHierSystem k ifaces)
    (inp : TriBits sys.glue.nIn) (gSt : TriBits sys.glue.nReg)
    (subSt : (s : Fin k) → TriBits (sys.subs s).nReg) (s : Fin k) (j : Fin (ifaces s).nOut) :
    triSysSubOut sys inp gSt subSt s j =
      (sys.subs s).outFn (TriBits.cast (sys.subInOk s).symm (triSysSubIn sys inp gSt subSt s))
        (subSt s) (j.cast (sys.subOutOk s).symm) := by
  unfold triSysSubOut
  conv => lhs; unfold evalTriPort
  dsimp only
  apply sys.subRespects
  intro i hi
  simp [triSysSubIn, hi]

/-- Recursive reader for flattened ternary `(glue, sub[0..k-1])` state arrays. -/
def readPackedTri {k : Nat} (f : Fin k → Nat) (gN : Nat) (gSt : TriBits gN)
    (sSt : (s : Fin k) → TriBits (f s)) :
    (m : Nat) → m ≤ k → (idx : Nat) → idx < gN + prefixSum f m → Tri
  | 0, _, idx, h => gSt ⟨idx, by simpa [prefixSum] using h⟩
  | m + 1, hm, idx, h =>
    if hlt : idx < gN + prefixSum f m then
      readPackedTri f gN gSt sSt m (Nat.le_of_lt hm) idx hlt
    else
      have hm' : m < k := hm
      let off := idx - (gN + prefixSum f m)
      have hoff : off < f ⟨m, hm'⟩ := by
        have hps := prefixSum_succ_lt f hm'
        omega
      sSt ⟨m, hm'⟩ ⟨off, hoff⟩

private theorem readPackedTri_glue {k : Nat} (f : Fin k → Nat) (gN : Nat) (gSt : TriBits gN)
    (sSt : (s : Fin k) → TriBits (f s)) (m : Nat) (hm : m ≤ k)
    (i : Fin gN) (hi : i.val < gN + prefixSum f m) :
    readPackedTri f gN gSt sSt m hm i.val hi = gSt i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold readPackedTri
    have hlt : i.val < gN + prefixSum f m := by omega
    simp only [hlt, ↓reduceDIte]
    exact ih (Nat.le_of_lt hm) hlt

private theorem readPackedTri_sub {k : Nat} (f : Fin k → Nat) (gN : Nat) (gSt : TriBits gN)
    (sSt : (s : Fin k) → TriBits (f s)) (m : Nat) (hm : m ≤ k)
    (s : Fin k) (hs : s.val < m) (j : Fin (f s))
    (hj : gN + prefixSum f s.val + j.val < gN + prefixSum f m) :
    readPackedTri f gN gSt sSt m hm (gN + prefixSum f s.val + j.val) hj = sSt s j := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold readPackedTri
    by_cases hsm : s.val < m
    · have h1 : prefixSum f s.val + j.val < prefixSum f (s.val + 1) := by
        rw [prefixSum_succ_lt f s.isLt]
        simp only [Fin.eta]
        exact Nat.add_lt_add_left j.isLt _
      have h2 : prefixSum f (s.val + 1) ≤ prefixSum f m := prefixSum_mono f hsm
      have hlt : gN + prefixSum f s.val + j.val < gN + prefixSum f m := by omega
      simp only [hlt, ↓reduceDIte]
      exact ih (Nat.le_of_lt hm) hsm hlt
    · have hEq : s.val = m := by omega
      have hge : ¬ (gN + prefixSum f s.val + j.val < gN + prefixSum f m) := by
        rw [hEq]; omega
      simp only [hge, ↓reduceDIte]
      rcases s with ⟨sv, hltS⟩
      dsimp only at hEq
      subst hEq
      have hoff : gN + prefixSum f sv + j.val - (gN + prefixSum f sv) = j.val := by omega
      congr 1
      exact Fin.ext hoff

/-- Pack ternary glue state and all `k` submodule states into one flat register vector. -/
def packTriState {k : Nat} (f : Fin k → Nat) (gN : Nat) (gSt : TriBits gN)
    (sSt : (s : Fin k) → TriBits (f s)) : TriBits (gN + prefixSum f k) :=
  fun idx => readPackedTri f gN gSt sSt k (Nat.le_refl k) idx.val idx.isLt

/-- Extract the ternary glue register slice from a flattened system state. -/
def unpackTriGlue {k : Nat} (f : Fin k → Nat) (gN : Nat)
    (st : TriBits (gN + prefixSum f k)) : TriBits gN :=
  fun i => st ⟨i.val, by omega⟩

/-- Extract submodule slot `s`'s ternary register slice from a flattened system state. -/
def unpackTriSub {k : Nat} (f : Fin k → Nat) (gN : Nat)
    (st : TriBits (gN + prefixSum f k)) (s : Fin k) : TriBits (f s) :=
  fun j => st ⟨gN + prefixSum f s.val + j.val, by
    have := prefixSum_slot_lt f s j.isLt
    omega⟩

@[simp] theorem unpackTriGlue_packTriState {k : Nat} (f : Fin k → Nat) (gN : Nat)
    (gSt : TriBits gN) (sSt : (s : Fin k) → TriBits (f s)) :
    unpackTriGlue f gN (packTriState f gN gSt sSt) = gSt := by
  funext i
  unfold unpackTriGlue packTriState
  exact readPackedTri_glue f gN gSt sSt k (Nat.le_refl k) i _

@[simp] theorem unpackTriSub_packTriState {k : Nat} (f : Fin k → Nat) (gN : Nat)
    (gSt : TriBits gN) (sSt : (s : Fin k) → TriBits (f s)) (s : Fin k) :
    unpackTriSub f gN (packTriState f gN gSt sSt) s = sSt s := by
  funext j
  unfold unpackTriSub packTriState
  exact readPackedTri_sub f gN gSt sSt k (Nat.le_refl k) s s.isLt j _

/-- Compose a `TriHierSystem k` into a single flat closed `TernaryCircuit`. -/
def composeTernaryCircuit {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sys : TriHierSystem k ifaces) : TernaryCircuit where
  nIn := sys.glue.nIn
  nOut := sys.glue.nOut
  nReg := sys.glue.nReg + prefixSum (fun s => (sys.subs s).nReg) k
  nX := 0
  initOk := fun st =>
    let gSt := unpackTriGlue (fun s => (sys.subs s).nReg) sys.glue.nReg st
    let sSt := unpackTriSub (fun s => (sys.subs s).nReg) sys.glue.nReg st
    sys.glue.initOk gSt ∧ ∀ s, (sys.subs s).initOk (sSt s)
  assume := fun inp st =>
    let f := fun s => (sys.subs s).nReg
    let gSt := unpackTriGlue f sys.glue.nReg st
    let sSt := unpackTriSub f sys.glue.nReg st
    let subIn := triSysSubIn sys inp gSt sSt
    sys.glue.assume inp gSt ∧
      ∀ s, (sys.subs s).assume (TriBits.cast (sys.subInOk s).symm (subIn s)) (sSt s)
  nextLogic := fun inp st _ =>
    let f := fun s => (sys.subs s).nReg
    let gSt := unpackTriGlue f sys.glue.nReg st
    let sSt := unpackTriSub f sys.glue.nReg st
    let subIn := triSysSubIn sys inp gSt sSt
    let subOut := triSysSubOut sys inp gSt sSt
    packTriState f sys.glue.nReg
      (sys.glue.nextState inp gSt subOut)
      (fun s => (sys.subs s).nextState (TriBits.cast (sys.subInOk s).symm (subIn s)) (sSt s))
  outLogic := fun inp st _ =>
    let f := fun s => (sys.subs s).nReg
    let gSt := unpackTriGlue f sys.glue.nReg st
    let sSt := unpackTriSub f sys.glue.nReg st
    sys.glue.outFn inp gSt (triSysSubOut sys inp gSt sSt)

private theorem composeTernaryCircuit_nextState_eq {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sys : TriHierSystem k ifaces) (inp : TriBits sys.glue.nIn)
    (st : TriBits (composeTernaryCircuit sys).nReg) :
    (composeTernaryCircuit sys).nextState inp st =
      let f := fun s => (sys.subs s).nReg
      let gSt := unpackTriGlue f sys.glue.nReg st
      let sSt := unpackTriSub f sys.glue.nReg st
      let subIn := triSysSubIn sys inp gSt sSt
      let subOut := triSysSubOut sys inp gSt sSt
      packTriState f sys.glue.nReg
        (sys.glue.nextState inp gSt subOut)
        (fun s => (sys.subs s).nextState
          (TriBits.cast (sys.subInOk s).symm (subIn s)) (sSt s)) := by
  funext i
  simp [TernaryCircuit.nextState, composeTernaryCircuit, triMux_false, triMux_true]

/-- 1-step ternary refinement obligation on the top-level glue circuits. -/
def TriGlueStepMiterHolds {k : Nat} {ifaces : Fin k → BlackboxIface}
    (glueS : TriGlueCircuit k ifaces) (glueI : GlueCircuit k ifaces)
    (hIn : glueI.nIn = glueS.nIn) (hOut : glueI.nOut = glueS.nOut)
    (R_glue Inv_glue : TriBits glueS.nReg → Bits glueI.nReg → Prop)
    (subInAssumeS : (s : Fin k) → TriBits (ifaces s).nIn → Prop)
    (subInAssumeI : (s : Fin k) → Bits (ifaces s).nIn → Prop) : Prop :=
  ∀ (inpS : TriBits glueS.nIn) (inpI : Bits glueI.nIn)
    (gStS : TriBits glueS.nReg) (gStI : Bits glueI.nReg)
    (subOutS : (s : Fin k) → TriBits (ifaces s).nOut)
    (subOutI : (s : Fin k) → Bits (ifaces s).nOut),
    VecRefines inpS (Bits.cast hIn inpI) →
    (∀ s, VecRefines (subOutS s) (subOutI s)) →
    glueS.assume inpS gStS →
    glueI.assume inpI gStI →
    R_glue gStS gStI →
    Inv_glue gStS gStI →
    VecRefines (glueS.outFn inpS gStS subOutS) (Bits.cast hOut (glueI.outFn inpI gStI subOutI)) ∧
    R_glue (glueS.nextState inpS gStS subOutS) (glueI.nextState inpI gStI subOutI) ∧
    Inv_glue (glueS.nextState inpS gStS subOutS) (glueI.nextState inpI gStI subOutI) ∧
    (∀ s : Fin k,
      VecRefines (glueS.subInFn inpS gStS subOutS s) (glueI.subInFn inpI gStI subOutI s) ∧
      subInAssumeS s (glueS.subInFn inpS gStS subOutS s) ∧
      subInAssumeI s (glueI.subInFn inpI gStI subOutI s))

/-- Product state relation lifted from glue and per-submodule ternary-to-2-valued relations
to flattened composed system states. -/
def TriProdStateRel {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sysS : TriHierSystem k ifaces) (sysI : HierSystem k ifaces)
    (R_glue : TriBits sysS.glue.nReg → Bits sysI.glue.nReg → Prop)
    (subR : (s : Fin k) → TriBits (sysS.subs s).nReg → Bits (sysI.subs s).nReg → Prop)
    (stS : TriBits (composeTernaryCircuit sysS).nReg)
    (stI : Bits (composeCircuit sysI).nReg) : Prop :=
  R_glue
    (unpackTriGlue (fun s => (sysS.subs s).nReg) sysS.glue.nReg stS)
    (unpackGlue (fun s => (sysI.subs s).nReg) sysI.glue.nReg stI) ∧
  ∀ s : Fin k,
    subR s
      (unpackTriSub (fun s => (sysS.subs s).nReg) sysS.glue.nReg stS s)
      (unpackSub (fun s => (sysI.subs s).nReg) sysI.glue.nReg stI s)

private theorem tri_hier_ports_refine {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sysS : TriHierSystem k ifaces) (sysI : HierSystem k ifaces)
    (hIn : sysI.glue.nIn = sysS.glue.nIn) (hOut : sysI.glue.nOut = sysS.glue.nOut)
    (R_glue Inv_glue : TriBits sysS.glue.nReg → Bits sysI.glue.nReg → Prop)
    (subR subInv : (s : Fin k) → TriBits (sysS.subs s).nReg → Bits (sysI.subs s).nReg → Prop)
    (subInAssumeS : (s : Fin k) → TriBits (ifaces s).nIn → Prop)
    (subInAssumeI : (s : Fin k) → Bits (ifaces s).nIn → Prop)
    (hGlue : TriGlueStepMiterHolds sysS.glue sysI.glue hIn hOut R_glue Inv_glue
      subInAssumeS subInAssumeI)
    (hSubs : ∀ s : Fin k,
      DualRailStepMiterHolds (sysS.subs s) (sysI.subs s)
        ((sysI.subInOk s).trans (sysS.subInOk s).symm)
        ((sysI.subOutOk s).trans (sysS.subOutOk s).symm)
        (subR s) (subInv s))
    (hDomSMix : ∀ s (j : Fin (ifaces s).nOut) inpS' inpI' stS,
      (sysS.subs s).assume (TriBits.cast (sysS.subInOk s).symm inpS') stS →
      subInAssumeI s inpI' →
      (sysS.subs s).assume
        (TriBits.cast (sysS.subInOk s).symm
          (fun i => if sysS.subDep s j i then inpS' i else Tri.ofBool (inpI' i)))
        stS)
    (hDomI : ∀ s inpI' stI, subInAssumeI s inpI' →
      (sysI.subs s).assume (Bits.cast (sysI.subInOk s).symm inpI') stI)
    (inpS : TriBits sysS.glue.nIn) (inpI : Bits sysI.glue.nIn)
    (gStS : TriBits sysS.glue.nReg) (gStI : Bits sysI.glue.nReg)
    (sStS : (s : Fin k) → TriBits (sysS.subs s).nReg)
    (sStI : (s : Fin k) → Bits (sysI.subs s).nReg)
    (hInR : VecRefines inpS (Bits.cast hIn inpI))
    (hAS : sysS.glue.assume inpS gStS) (hAI : sysI.glue.assume inpI gStI)
    (hASub : ∀ s, (sysS.subs s).assume
      (TriBits.cast (sysS.subInOk s).symm (triSysSubIn sysS inpS gStS sStS s)) (sStS s))
    (hRG : R_glue gStS gStI) (hIG : Inv_glue gStS gStI)
    (hRS : ∀ s, subR s (sStS s) (sStI s)) (hIS : ∀ s, subInv s (sStS s) (sStI s)) :
    (∀ s i, Refines (triSysSubIn sysS inpS gStS sStS s i)
                    (sysSubIn sysI inpI gStI sStI s i)) ∧
    (∀ s j, Refines (triSysSubOut sysS inpS gStS sStS s j)
                    (sysSubOut sysI inpI gStI sStI s j)) := by
  let inS := triSysSubIn sysS inpS gStS sStS
  let inI := sysSubIn sysI inpI gStI sStI
  let outS := triSysSubOut sysS inpS gStS sStS
  let outI := sysSubOut sysI inpI gStI sStI
  have hGlueOutI := hGlue inpS inpI gStS gStI
    (fun s => TriBits.ofBits (outI s)) outI hInR
    (fun s => vecRefines_ofBits (outI s)) hAS hAI hRG hIG
  have hInAssumeI : ∀ s, subInAssumeI s (inI s) := by
    intro s
    have hfx : inI s = sysI.glue.subInFn inpI gStI outI s := by
      funext i; exact sysSubIn_eq sysI inpI gStI sStI s i
    rw [hfx]
    exact (hGlueOutI.2.2.2 s).2.2
  have hMain : ∀ n : Nat, ∀ p : Port k ifaces, sysS.rank p ≤ n →
      match p with
      | .subIn s i => Refines (inS s i) (inI s i)
      | .subOut s j => Refines (outS s j) (outI s j) := by
    intro n
    induction n using tri_strong_nat_ind with
    | h n ih =>
      intro p hp
      cases p with
      | subIn s' i =>
        dsimp only [inS, inI]
        rw [triSysSubIn_eq sysS, sysSubIn_eq sysI]
        let outMix : (s : Fin k) → TriBits (ifaces s).nOut := fun s j =>
          if sysS.glueDep s' i s j then triSysSubOut sysS inpS gStS sStS s j
          else Tri.ofBool (outI s j)
        have hDepEq : sysS.glue.subInFn inpS gStS (triSysSubOut sysS inpS gStS sStS) s' i =
            sysS.glue.subInFn inpS gStS outMix s' i := by
          apply sysS.glueRespects
          intro s j hj
          simp [outMix, hj]
        have hMixRef : ∀ s, VecRefines (outMix s) (outI s) := by
          intro s j
          dsimp only [outMix]
          split
          · next hdep =>
            have hr := sysS.acyclic (.subOut s j) (.subIn s' i) (.glue hdep)
            exact ih (sysS.rank (.subOut s j)) (by omega) (.subOut s j) (Nat.le_refl _)
          · simp
        rw [hDepEq]
        have hg := hGlue inpS inpI gStS gStI outMix outI hInR hMixRef hAS hAI hRG hIG
        exact (hg.2.2.2 s').1 i
      | subOut s j =>
        dsimp only [outS, outI]
        rw [triSysSubOut_eq sysS, sysSubOut_eq sysI]
        let inMix : TriBits (ifaces s).nIn := fun i =>
          if sysS.subDep s j i then triSysSubIn sysS inpS gStS sStS s i
          else Tri.ofBool (inI s i)
        have hDepEq :
            (sysS.subs s).outFn
              (TriBits.cast (sysS.subInOk s).symm (triSysSubIn sysS inpS gStS sStS s))
              (sStS s) (j.cast (sysS.subOutOk s).symm) =
            (sysS.subs s).outFn
              (TriBits.cast (sysS.subInOk s).symm inMix)
              (sStS s) (j.cast (sysS.subOutOk s).symm) := by
          apply sysS.subRespects
          intro i hi
          simp [inMix, hi]
        have hMixRef : VecRefines inMix (inI s) := by
          intro i
          dsimp only [inMix]
          split
          · next hdep =>
            have hr := sysS.acyclic (.subIn s i) (.subOut s j) (.sub hdep)
            exact ih (sysS.rank (.subIn s i)) (by omega) (.subIn s i) (Nat.le_refl _)
          · simp
        rw [hDepEq]
        have hSubStep := hSubs s
          (TriBits.cast (sysS.subInOk s).symm inMix)
          (Bits.cast (sysI.subInOk s).symm (inI s))
          (sStS s) (sStI s)
          (by simpa [TriBits.cast_cast, Bits.cast_cast] using
            vecRefines_cast (sysS.subInOk s).symm hMixRef)
          (hDomSMix s j (triSysSubIn sysS inpS gStS sStS s) (inI s) (sStS s) (hASub s)
            (hInAssumeI s))
          (hDomI s (inI s) (sStI s) (hInAssumeI s))
          (hRS s) (hIS s)
        have hOutRef := hSubStep.1 (j.cast (sysS.subOutOk s).symm)
        simpa [Bits.cast_apply, TriBits.cast_apply] using hOutRef
  exact ⟨fun s i => hMain (sysS.rank (.subIn s i)) (.subIn s i) (Nat.le_refl _),
         fun s j => hMain (sysS.rank (.subOut s j)) (.subOut s j) (Nat.le_refl _)⟩

/-- Compositional dual-rail step-miter theorem: per-submodule `DualRailStepMiterHolds` plus
`TriGlueStepMiterHolds` and port-level acyclicity yield `DualRailStepMiterHolds` for the
composed full-system circuits under the product state relation and invariant. -/
theorem ternaryRefines_compose_stepMiter {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sysS : TriHierSystem k ifaces) (sysI : HierSystem k ifaces)
    (hIn : sysI.glue.nIn = sysS.glue.nIn) (hOut : sysI.glue.nOut = sysS.glue.nOut)
    (R_glue Inv_glue : TriBits sysS.glue.nReg → Bits sysI.glue.nReg → Prop)
    (subR subInv : (s : Fin k) → TriBits (sysS.subs s).nReg → Bits (sysI.subs s).nReg → Prop)
    (subInAssumeS : (s : Fin k) → TriBits (ifaces s).nIn → Prop)
    (subInAssumeI : (s : Fin k) → Bits (ifaces s).nIn → Prop)
    (hGlue : TriGlueStepMiterHolds sysS.glue sysI.glue hIn hOut R_glue Inv_glue
      subInAssumeS subInAssumeI)
    (hSubs : ∀ s : Fin k,
      DualRailStepMiterHolds (sysS.subs s) (sysI.subs s)
        ((sysI.subInOk s).trans (sysS.subInOk s).symm)
        ((sysI.subOutOk s).trans (sysS.subOutOk s).symm)
        (subR s) (subInv s))
    (hDomS : ∀ s inpS' stS, subInAssumeS s inpS' →
      (sysS.subs s).assume (TriBits.cast (sysS.subInOk s).symm inpS') stS)
    (hDomSMix : ∀ s (j : Fin (ifaces s).nOut) inpS' inpI' stS,
      (sysS.subs s).assume (TriBits.cast (sysS.subInOk s).symm inpS') stS →
      subInAssumeI s inpI' →
      (sysS.subs s).assume
        (TriBits.cast (sysS.subInOk s).symm
          (fun i => if sysS.subDep s j i then inpS' i else Tri.ofBool (inpI' i)))
        stS)
    (hDomI : ∀ s inpI' stI, subInAssumeI s inpI' →
      (sysI.subs s).assume (Bits.cast (sysI.subInOk s).symm inpI') stI) :
    DualRailStepMiterHolds (composeTernaryCircuit sysS) (composeCircuit sysI) hIn hOut
      (TriProdStateRel sysS sysI R_glue subR)
      (TriProdStateRel sysS sysI Inv_glue subInv) := by
  intro inpS inpI stS stI hInR hAS hAI hR hInv
  dsimp only [composeTernaryCircuit, composeCircuit] at hAS hAI
  let fS := fun s => (sysS.subs s).nReg
  let fI := fun s => (sysI.subs s).nReg
  let gStS := unpackTriGlue fS sysS.glue.nReg stS
  let sStS := unpackTriSub fS sysS.glue.nReg stS
  let gStI := unpackGlue fI sysI.glue.nReg stI
  let sStI := unpackSub fI sysI.glue.nReg stI
  have hPorts := tri_hier_ports_refine sysS sysI hIn hOut R_glue Inv_glue subR subInv
    subInAssumeS subInAssumeI hGlue hSubs hDomSMix hDomI inpS inpI gStS gStI sStS sStI
    hInR hAS.1 hAI.1 hAS.2 hR.1 hInv.1 hR.2 hInv.2
  have hOutRef : ∀ s, VecRefines (triSysSubOut sysS inpS gStS sStS s)
      (sysSubOut sysI inpI gStI sStI s) := fun s j => hPorts.2 s j
  have hInRef : ∀ s, VecRefines (triSysSubIn sysS inpS gStS sStS s)
      (sysSubIn sysI inpI gStI sStI s) := fun s i => hPorts.1 s i
  have hg := hGlue inpS inpI gStS gStI
    (triSysSubOut sysS inpS gStS sStS) (sysSubOut sysI inpI gStI sStI)
    hInR hOutRef hAS.1 hAI.1 hR.1 hInv.1
  have hSubSteps : ∀ s : Fin k,
      subR s
        ((sysS.subs s).nextState
          (TriBits.cast (sysS.subInOk s).symm (triSysSubIn sysS inpS gStS sStS s)) (sStS s))
        ((sysI.subs s).nextState
          (Bits.cast (sysI.subInOk s).symm (sysSubIn sysI inpI gStI sStI s)) (sStI s)) ∧
      subInv s
        ((sysS.subs s).nextState
          (TriBits.cast (sysS.subInOk s).symm (triSysSubIn sysS inpS gStS sStS s)) (sStS s))
        ((sysI.subs s).nextState
          (Bits.cast (sysI.subInOk s).symm (sysSubIn sysI inpI gStI sStI s)) (sStI s)) := by
    intro s
    have hInSAssume : subInAssumeS s (triSysSubIn sysS inpS gStS sStS s) := by
      have hfx : triSysSubIn sysS inpS gStS sStS s =
          sysS.glue.subInFn inpS gStS (triSysSubOut sysS inpS gStS sStS) s := by
        funext i; exact triSysSubIn_eq sysS inpS gStS sStS s i
      rw [hfx]
      exact (hg.2.2.2 s).2.1
    have hInIAssume : subInAssumeI s (sysSubIn sysI inpI gStI sStI s) := by
      have hfx : sysSubIn sysI inpI gStI sStI s =
          sysI.glue.subInFn inpI gStI (sysSubOut sysI inpI gStI sStI) s := by
        funext i; exact sysSubIn_eq sysI inpI gStI sStI s i
      rw [hfx]
      exact (hg.2.2.2 s).2.2
    have hSub := hSubs s
      (TriBits.cast (sysS.subInOk s).symm (triSysSubIn sysS inpS gStS sStS s))
      (Bits.cast (sysI.subInOk s).symm (sysSubIn sysI inpI gStI sStI s))
      (sStS s) (sStI s)
      (by simpa [TriBits.cast_cast, Bits.cast_cast] using
        vecRefines_cast (sysS.subInOk s).symm (hInRef s))
      (hDomS s _ (sStS s) hInSAssume)
      (hDomI s _ (sStI s) hInIAssume)
      (hR.2 s) (hInv.2 s)
    exact ⟨hSub.2.1, hSub.2.2⟩
  have hNextEq : (composeTernaryCircuit sysS).nextState inpS stS =
      packTriState fS sysS.glue.nReg
        (sysS.glue.nextState inpS gStS (triSysSubOut sysS inpS gStS sStS))
        (fun s => (sysS.subs s).nextState
          (TriBits.cast (sysS.subInOk s).symm (triSysSubIn sysS inpS gStS sStS s)) (sStS s)) :=
    composeTernaryCircuit_nextState_eq sysS inpS stS
  refine ⟨?_, ⟨?_, fun s => ?_⟩, ⟨?_, fun s => ?_⟩⟩
  · simpa [TernaryCircuit.outFn, composeTernaryCircuit, composeCircuit] using hg.1
  · dsimp only [TriProdStateRel, composeCircuit]
    rw [hNextEq, unpackTriGlue_packTriState, unpackGlue_packState]
    exact hg.2.1
  · dsimp only [TriProdStateRel, composeCircuit]
    rw [hNextEq, unpackTriSub_packTriState, unpackSub_packState]
    exact (hSubSteps s).1
  · dsimp only [TriProdStateRel, composeCircuit]
    rw [hNextEq, unpackTriGlue_packTriState, unpackGlue_packState]
    exact hg.2.2.1
  · dsimp only [TriProdStateRel, composeCircuit]
    rw [hNextEq, unpackTriSub_packTriState, unpackSub_packState]
    exact (hSubSteps s).2

/-- Hierarchical / compositional ternary refinement theorem: if every submodule pair
satisfies dual-rail refinement, the glue circuits refine, and the port dependency graph is
acyclic, then the composed full-system circuits satisfy `TernaryTraceRefines`. -/
theorem ternaryRefines_compose {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sysS : TriHierSystem k ifaces) (sysI : HierSystem k ifaces)
    (hIn : sysI.glue.nIn = sysS.glue.nIn) (hOut : sysI.glue.nOut = sysS.glue.nOut)
    (R_glue Inv_glue : TriBits sysS.glue.nReg → Bits sysI.glue.nReg → Prop)
    (subR subInv : (s : Fin k) → TriBits (sysS.subs s).nReg → Bits (sysI.subs s).nReg → Prop)
    (subInAssumeS : (s : Fin k) → TriBits (ifaces s).nIn → Prop)
    (subInAssumeI : (s : Fin k) → Bits (ifaces s).nIn → Prop)
    (hGlue : TriGlueStepMiterHolds sysS.glue sysI.glue hIn hOut R_glue Inv_glue
      subInAssumeS subInAssumeI)
    (hSubs : ∀ s : Fin k,
      DualRailStepMiterHolds (sysS.subs s) (sysI.subs s)
        ((sysI.subInOk s).trans (sysS.subInOk s).symm)
        ((sysI.subOutOk s).trans (sysS.subOutOk s).symm)
        (subR s) (subInv s))
    (hDomS : ∀ s inpS' stS, subInAssumeS s inpS' →
      (sysS.subs s).assume (TriBits.cast (sysS.subInOk s).symm inpS') stS)
    (hDomSMix : ∀ s (j : Fin (ifaces s).nOut) inpS' inpI' stS,
      (sysS.subs s).assume (TriBits.cast (sysS.subInOk s).symm inpS') stS →
      subInAssumeI s inpI' →
      (sysS.subs s).assume
        (TriBits.cast (sysS.subInOk s).symm
          (fun i => if sysS.subDep s j i then inpS' i else Tri.ofBool (inpI' i)))
        stS)
    (hDomI : ∀ s inpI' stI, subInAssumeI s inpI' →
      (sysI.subs s).assume (Bits.cast (sysI.subInOk s).symm inpI') stI) :
    TernaryTraceRefines (composeTernaryCircuit sysS) (composeCircuit sysI) hIn hOut
      (fun stS stI =>
        TriProdStateRel sysS sysI R_glue subR stS stI ∧
        TriProdStateRel sysS sysI Inv_glue subInv stS stI) :=
  dualRail_simStep_implies_ternaryRefines
    (ternaryRefines_compose_stepMiter sysS sysI hIn hOut R_glue Inv_glue subR subInv
      subInAssumeS subInAssumeI hGlue hSubs hDomS hDomSMix hDomI)

/-- Compatibility bridge to `Cec.Seq.Compose`: any 2-valued `HierSystem` equivalence proved
via `compose_equiv` lifts directly to `TernaryTraceRefines` on `composeCircuit sysG`. -/
theorem compose_equiv_lifts_to_ternaryRefines {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sysG sysI : HierSystem k ifaces)
    (hIn : sysI.glue.nIn = sysG.glue.nIn) (hOut : sysI.glue.nOut = sysG.glue.nOut)
    (R_glue Inv_glue : Bits sysG.glue.nReg → Bits sysI.glue.nReg → Prop)
    (subR subInv : (s : Fin k) → Bits (sysG.subs s).nReg → Bits (sysI.subs s).nReg → Prop)
    (subInAssume : (s : Fin k) → Bits (ifaces s).nIn → Prop)
    (hGlue : GlueStepMiterHolds sysG.glue sysI.glue hIn hOut R_glue Inv_glue subInAssume)
    (hSubs : ∀ s : Fin k,
      StepMiterHolds (sysG.subs s) (sysI.subs s)
        ((sysI.subInOk s).trans (sysG.subInOk s).symm)
        ((sysI.subOutOk s).trans (sysG.subOutOk s).symm)
        (subR s) (subInv s))
    (hDomG : ∀ s inp' stG, subInAssume s inp' →
      (sysG.subs s).assume (Bits.cast (sysG.subInOk s).symm inp') stG)
    (hDomI : ∀ s inp' stI, subInAssume s inp' →
      (sysI.subs s).assume (Bits.cast (sysI.subInOk s).symm inp') stI) :
    TernaryTraceRefines (composeCircuit sysG).toTernary (composeCircuit sysI) hIn hOut
      (fun stS stI =>
        ∃ stG : Bits (composeCircuit sysG).nReg,
          stS = TriBits.ofBits stG ∧
          ProdStateRel sysG sysI R_glue subR stG stI ∧
          ProdStateRel sysG sysI Inv_glue subInv stG stI) := by
  have heq := compose_equiv sysG sysI hIn hOut R_glue Inv_glue subR subInv subInAssume
    hGlue hSubs hDomG hDomI
  intro sS0 sI0 hInitS hInitI hR0 trS trI hInR hAssS hAssI t
  rcases hR0 with ⟨stG0, rfl, hRG0, hIG0⟩
  rcases hInitS with ⟨stG0', hEq0, hInitG0⟩
  have hst0 : stG0 = stG0' := by
    funext i
    exact Tri.ofBool_injective (congrFun hEq0 i)
  subst hst0
  have htrEx : ∀ k, ∃ ib : Bits (composeCircuit sysG).nIn,
      trS k = TriBits.ofBits ib ∧ trI k = Bits.cast hIn.symm ib := by
    intro k
    rcases hAssS k with ⟨ib, _, hib, _, _⟩
    refine ⟨ib, hib, ?_⟩
    have hr : @VecRefines (composeCircuit sysG).nIn
        (TriBits.ofBits ib) (Bits.cast hIn (trI k)) := by
      have hk := hInR k
      rw [hib] at hk
      exact hk
    rw [vecRefines_ofBits_iff] at hr
    funext i
    have h1 := congrFun hr (i.cast hIn)
    dsimp only [Bits.cast] at h1
    change trI k ⟨i.val, i.isLt⟩ = ib (i.cast hIn) at h1
    exact h1
  let trG : Nat → Bits (composeCircuit sysG).nIn := fun k => (htrEx k).choose
  have htrS : ∀ k, trS k = TriBits.ofBits (trG k) := fun k => (htrEx k).choose_spec.1
  have htrI : ∀ k, trI k = Bits.cast hIn.symm (trG k) := fun k => (htrEx k).choose_spec.2
  have htrSFun : trS = fun k => TriBits.ofBits (trG k) := funext htrS
  have htrIFun : trI = fun k => Bits.cast hIn.symm (trG k) := funext htrI
  have hAssG : ∀ k, (composeCircuit sysG).assume (trG k)
      (stateAt (composeCircuit sysG) stG0 trG k) := by
    intro k
    rcases hAssS k with ⟨ib, sb, hib, hsb, has⟩
    have hibEq : ib = trG k := by
      funext i; exact Tri.ofBool_injective (congrFun (hib.symm.trans (htrS k)) i)
    subst hibEq
    have hstEq : (composeCircuit sysG).toTernary.stateAt (TriBits.ofBits stG0) trS k =
        TriBits.ofBits (stateAt (composeCircuit sysG) stG0 trG k) := by
      rw [htrSFun]; exact (composeCircuit sysG).toTernary_stateAt stG0 trG k
    have hsbEq : sb = stateAt (composeCircuit sysG) stG0 trG k := by
      funext i; exact Tri.ofBool_injective (congrFun (hsb.symm.trans hstEq) i)
    subst hsbEq
    exact has
  have hAssI' : ∀ k, (composeCircuit sysI).assume (Bits.cast hIn.symm (trG k))
      (stateAt (composeCircuit sysI) sI0 (fun m => Bits.cast hIn.symm (trG m)) k) := by
    intro k
    have hk := hAssI k
    rw [htrIFun] at hk
    exact hk
  have hTrace := heq stG0 sI0 hInitG0 hInitI ⟨hRG0, hIG0⟩ trG hAssG hAssI' t
  have hst_t : (composeCircuit sysG).toTernary.stateAt (TriBits.ofBits stG0) trS t =
      TriBits.ofBits (stateAt (composeCircuit sysG) stG0 trG t) :=
    (congrArg (fun x => (composeCircuit sysG).toTernary.stateAt (TriBits.ofBits stG0) x t)
      htrSFun).trans ((composeCircuit sysG).toTernary_stateAt stG0 trG t)
  have hOutS : ((composeCircuit sysG).toTernary.runTrace (TriBits.ofBits stG0) trS t).2 =
      TriBits.ofBits ((composeCircuit sysG).outFn (trG t)
        (stateAt (composeCircuit sysG) stG0 trG t)) := by
    dsimp only [TernaryCircuit.runTrace]
    rw [hst_t, htrS t]
    exact (composeCircuit sysG).toTernary_outFn (trG t)
      (stateAt (composeCircuit sysG) stG0 trG t)
  have hOutI : Bits.cast hOut (runTrace (composeCircuit sysI) sI0 trI t).2 =
      Bits.cast hOut (runTrace (composeCircuit sysI) sI0
        (fun m => Bits.cast hIn.symm (trG m)) t).2 :=
    congrArg (fun x => Bits.cast hOut (runTrace (composeCircuit sysI) sI0 x t).2) htrIFun
  intro j
  have h1 : ((composeCircuit sysG).toTernary.runTrace (TriBits.ofBits stG0) trS t).2 j =
      Tri.ofBool ((composeCircuit sysG).outFn (trG t)
        (stateAt (composeCircuit sysG) stG0 trG t) j) :=
    congrFun hOutS j
  have h2 : Bits.cast hOut (runTrace (composeCircuit sysI) sI0 trI t).2 j =
      Bits.cast hOut (runTrace (composeCircuit sysI) sI0
        (fun m => Bits.cast hIn.symm (trG m)) t).2 j :=
    congrFun hOutI j
  have h3 : Bits.cast hOut (runTrace (composeCircuit sysI) sI0
        (fun m => Bits.cast hIn.symm (trG m)) t).2 j =
      (composeCircuit sysG).outFn (trG t) (stateAt (composeCircuit sysG) stG0 trG t) j :=
    congrFun hTrace j
  exact (refines_def_iff _ _).mpr fun b hb =>
    (h2.trans h3).trans (Tri.ofBool_injective (hb.symm.trans h1)).symm

end

end LeanQbe.T.Examples.Cec.Seq
