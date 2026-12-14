/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.CRealMat
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Flat 9-Op `SlvsDag`, Algebraic Slopes, Interval Enclosures, & Krawczyk Soundness over `CReal`
  (`NumOpt/Slvs/Spec/KrawczykMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, zero Brouwer topology) formalization of the `SLVS1` flat
topological 9-op DAG (`slvs1_krawczyk_abi.h` opcodes `0..8`), pure algebraic slope identities,
sound rational/dyadic interval enclosures, and the Krawczyk existence, uniqueness, regularity,
and exact `DOF = nVars - m` certification theorem over `Flint.Ref.CReal`:

1. **9-Op Flat Topological DAG (`SlvsOp`, `SlvsNode`, `SlvsDag`, `SlvsDagValid`)**:
   - Exact evaluation `evalDag`, domain predicates `DagDomainOk` / `DagStrictDomainOk`,
     full & active partial derivatives `fullDerivDag` / `derivDag`, and exact algebraic slopes
     `slopeDag` over any injective coordinate selection `selIdx : Fin m → Fin nVars`.
   - `dag_slope_identity`:
     `evalDag y i - evalDag x i = ∑_c slopeDag ... c * (y (sel c) - x (sel c))`
   - `dag_slope_diag_eq_deriv`: `slopeDag dag selIdx x x i c = derivDag dag selIdx x i c`
   - `derivDag_eq_fullDerivDag`: `derivDag dag selIdx x i c = fullDerivDag dag x i (selIdx c)`.
2. **Interval Enclosure Model (`KrawIv`, `CReal.inIv`, `DagValIvOk`, `DagSlopeIvOk`)**:
   - Exact bridge to `Flint.Ref.RatBall` (`KrawIv.ofRatBall`, `CReal.inIv_ofRatBall`) so both
     `iv64` endpoint intervals and `SlvsBall` dyadic balls satisfy `DagValIvOk` / `DagSlopeIvOk`.
   - `dag_iv_eval_sound`, `dag_iv_strict_eval_sound`, `dag_iv_slope_sound`.
3. **Crown Jewel Krawczyk Soundness (`krawczyk_core`, `krawczyk_existence_uniqueness_dof`)**:
   - Existence & uniqueness of an exact mathematical root `y_exact ∈ [Y]`,
   - Nonsingularity of `J_y(y)` everywhere on `[Y]` and invertibility of `R`,
   - Exact full row rank and `DOF = nVars - m` linear isomorphism `VecC (nVars - m) ≃ ker(J_F)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Spec

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs

/-! ## 1. Flat 9-Op Topological `SlvsDag`, Exact Evaluation, Derivatives, & Algebraic Slopes -/

@[expose] public section

/-- Flat DAG opcode matching `Slvs1Op` (`slvs1_krawczyk_abi.h:40-51`) verbatim (`0..8`). -/
inductive SlvsOp : Type
  | const   -- 0: consts[a]
  | param   -- 1: x[a]
  | add     -- 2: node[a] + node[b]
  | sub     -- 3: node[a] - node[b]
  | mul     -- 4: node[a] * node[b]
  | div     -- 5: node[a] / node[b]
  | neg     -- 6: -node[a]
  | sqrt    -- 7: sqrt(node[a])
  | square  -- 8: node[a]^2
  deriving DecidableEq, Repr, Inhabited

def SlvsOp.toNat : SlvsOp → Nat
  | .const  => 0
  | .param  => 1
  | .add    => 2
  | .sub    => 3
  | .mul    => 4
  | .div    => 5
  | .neg    => 6
  | .sqrt   => 7
  | .square => 8

def SlvsOp.ofNat? : Nat → Option SlvsOp
  | 0 => some .const
  | 1 => some .param
  | 2 => some .add
  | 3 => some .sub
  | 4 => some .mul
  | 5 => some .div
  | 6 => some .neg
  | 7 => some .sqrt
  | 8 => some .square
  | _ => none

/-- Single flat DAG node matching `Slvs1Node` (`op`, `a`, `b`). -/
structure SlvsNode where
  op : SlvsOp
  a  : Nat
  b  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Flat topological 9-op DAG (`nVars`, `nNodes`, `nConsts`, `nodes`, `consts`). -/
structure SlvsDag where
  nVars   : Nat
  nNodes  : Nat
  nConsts : Nat
  nodes   : Fin nNodes → SlvsNode
  consts  : Fin nConsts → Rat

/-- Strict topological & bounds validity of a flat `SlvsDag`. -/
def SlvsDagValid (dag : SlvsDag) : Prop :=
  ∀ i : Fin dag.nNodes,
    let nd := dag.nodes i
    match nd.op with
    | .const  => nd.a < dag.nConsts
    | .param  => nd.a < dag.nVars
    | .add | .sub | .mul | .div => nd.a < i.val ∧ nd.b < i.val
    | .neg | .sqrt | .square => nd.a < i.val

/-- Exact `CReal` evaluation of node `i : Nat` by well-founded recursion on `i`. -/
noncomputable def evalDagNat (dag : SlvsDag) (x : VecC dag.nVars) (i : Nat) : CReal :=
  if hi : i < dag.nNodes then
    let nd := dag.nodes ⟨i, hi⟩
    match nd.op with
    | .const  => if ha : nd.a < dag.nConsts then CReal.ofRat (dag.consts ⟨nd.a, ha⟩) else 0
    | .param  => if ha : nd.a < dag.nVars then x ⟨nd.a, ha⟩ else 0
    | .add    => (if _ : nd.a < i then evalDagNat dag x nd.a else 0) +
                 (if _ : nd.b < i then evalDagNat dag x nd.b else 0)
    | .sub    => (if _ : nd.a < i then evalDagNat dag x nd.a else 0) -
                 (if _ : nd.b < i then evalDagNat dag x nd.b else 0)
    | .mul    => (if _ : nd.a < i then evalDagNat dag x nd.a else 0) *
                 (if _ : nd.b < i then evalDagNat dag x nd.b else 0)
    | .div    => (if _ : nd.a < i then evalDagNat dag x nd.a else 0) /
                 (if _ : nd.b < i then evalDagNat dag x nd.b else 0)
    | .neg    => -(if _ : nd.a < i then evalDagNat dag x nd.a else 0)
    | .sqrt   => cSqrt (if _ : nd.a < i then evalDagNat dag x nd.a else 0)
    | .square =>
      let v := if _ : nd.a < i then evalDagNat dag x nd.a else 0
      v * v
  else 0
termination_by i

/-- Exact `CReal` evaluation of node `i : Fin dag.nNodes` at `x : VecC dag.nVars`. -/
noncomputable def evalDag (dag : SlvsDag) (x : VecC dag.nVars) (i : Fin dag.nNodes) : CReal :=
  evalDagNat dag x i.val

/-- Non-strict domain validity at `x`: every `div` has nonzero denominator, every `sqrt` has
nonnegative argument (sufficient for residual evaluation). -/
def DagDomainOk (dag : SlvsDag) (x : VecC dag.nVars) : Prop :=
  ∀ i : Fin dag.nNodes,
    let nd := dag.nodes i
    match nd.op with
    | .div  => ∀ hb : nd.b < dag.nNodes, evalDag dag x ⟨nd.b, hb⟩ ≠ 0
    | .sqrt => ∀ ha : nd.a < dag.nNodes, (0 : CReal) ≤ evalDag dag x ⟨nd.a, ha⟩
    | _     => True

/-- Strict domain validity at `x`: every `div` has nonzero denominator, every `sqrt` has
strictly positive argument (required for finite derivatives & slopes). -/
def DagStrictDomainOk (dag : SlvsDag) (x : VecC dag.nVars) : Prop :=
  ∀ i : Fin dag.nNodes,
    let nd := dag.nodes i
    match nd.op with
    | .div  => ∀ hb : nd.b < dag.nNodes, evalDag dag x ⟨nd.b, hb⟩ ≠ 0
    | .sqrt => ∀ ha : nd.a < dag.nNodes, (0 : CReal) < evalDag dag x ⟨nd.a, ha⟩
    | _     => True

/-- Exact forward-mode partial derivative `∂ node[i] / ∂ (x[selIdx c])` at `x`. -/
noncomputable def derivDagNat (dag : SlvsDag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (x : VecC dag.nVars) (i : Nat) (c : Fin m) : CReal :=
  if hi : i < dag.nNodes then
    let nd := dag.nodes ⟨i, hi⟩
    match nd.op with
    | .const  => 0
    | .param  => if ha : nd.a < dag.nVars then (if selIdx c = ⟨nd.a, ha⟩ then 1 else 0) else 0
    | .add    => (if _ : nd.a < i then derivDagNat dag selIdx x nd.a c else 0) +
                 (if _ : nd.b < i then derivDagNat dag selIdx x nd.b c else 0)
    | .sub    => (if _ : nd.a < i then derivDagNat dag selIdx x nd.a c else 0) -
                 (if _ : nd.b < i then derivDagNat dag selIdx x nd.b c else 0)
    | .mul    =>
      let u := if _ : nd.a < i then evalDagNat dag x nd.a else 0
      let v := if _ : nd.b < i then evalDagNat dag x nd.b else 0
      let du := if _ : nd.a < i then derivDagNat dag selIdx x nd.a c else 0
      let dv := if _ : nd.b < i then derivDagNat dag selIdx x nd.b c else 0
      v * du + u * dv
    | .div    =>
      let u := if _ : nd.a < i then evalDagNat dag x nd.a else 0
      let v := if _ : nd.b < i then evalDagNat dag x nd.b else 0
      let du := if _ : nd.a < i then derivDagNat dag selIdx x nd.a c else 0
      let dv := if _ : nd.b < i then derivDagNat dag selIdx x nd.b c else 0
      (v * du - u * dv) / (v * v)
    | .neg    => -(if _ : nd.a < i then derivDagNat dag selIdx x nd.a c else 0)
    | .sqrt   =>
      let u := if _ : nd.a < i then evalDagNat dag x nd.a else 0
      let du := if _ : nd.a < i then derivDagNat dag selIdx x nd.a c else 0
      du / (cSqrt u + cSqrt u)
    | .square =>
      let u := if _ : nd.a < i then evalDagNat dag x nd.a else 0
      let du := if _ : nd.a < i then derivDagNat dag selIdx x nd.a c else 0
      (u + u) * du
  else 0
termination_by i

/-- Exact partial derivative `∂ node[i] / ∂ (x[selIdx c])` at `x`. -/
noncomputable def derivDag (dag : SlvsDag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (x : VecC dag.nVars) (i : Fin dag.nNodes) (c : Fin m) : CReal :=
  derivDagNat dag selIdx x i.val c

/-- Full partial derivative `∂ node[i] / ∂ x_k` with respect to any variable `k : Fin nVars`. -/
noncomputable def fullDerivDag (dag : SlvsDag) (x : VecC dag.nVars)
    (i : Fin dag.nNodes) (k : Fin dag.nVars) : CReal :=
  derivDag dag id x i k

/-- Exact algebraic slope `S_c(i; x, y)` satisfying
`evalDag y i - evalDag x i = ∑_c S_c(i; x, y) * (y (selIdx c) - x (selIdx c))`. -/
noncomputable def slopeDagNat (dag : SlvsDag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (x y : VecC dag.nVars) (i : Nat) (c : Fin m) : CReal :=
  if hi : i < dag.nNodes then
    let nd := dag.nodes ⟨i, hi⟩
    match nd.op with
    | .const  => 0
    | .param  => if ha : nd.a < dag.nVars then (if selIdx c = ⟨nd.a, ha⟩ then 1 else 0) else 0
    | .add    => (if _ : nd.a < i then slopeDagNat dag selIdx x y nd.a c else 0) +
                 (if _ : nd.b < i then slopeDagNat dag selIdx x y nd.b c else 0)
    | .sub    => (if _ : nd.a < i then slopeDagNat dag selIdx x y nd.a c else 0) -
                 (if _ : nd.b < i then slopeDagNat dag selIdx x y nd.b c else 0)
    | .mul    =>
      let u := if _ : nd.a < i then evalDagNat dag x nd.a else 0
      let v' := if _ : nd.b < i then evalDagNat dag y nd.b else 0
      let su := if _ : nd.a < i then slopeDagNat dag selIdx x y nd.a c else 0
      let sv := if _ : nd.b < i then slopeDagNat dag selIdx x y nd.b c else 0
      v' * su + u * sv
    | .div    =>
      let u := if _ : nd.a < i then evalDagNat dag x nd.a else 0
      let v := if _ : nd.b < i then evalDagNat dag x nd.b else 0
      let v' := if _ : nd.b < i then evalDagNat dag y nd.b else 0
      let su := if _ : nd.a < i then slopeDagNat dag selIdx x y nd.a c else 0
      let sv := if _ : nd.b < i then slopeDagNat dag selIdx x y nd.b c else 0
      (v * su - u * sv) / (v * v')
    | .neg    => -(if _ : nd.a < i then slopeDagNat dag selIdx x y nd.a c else 0)
    | .sqrt   =>
      let u := if _ : nd.a < i then evalDagNat dag x nd.a else 0
      let u' := if _ : nd.a < i then evalDagNat dag y nd.a else 0
      let su := if _ : nd.a < i then slopeDagNat dag selIdx x y nd.a c else 0
      su / (cSqrt u' + cSqrt u)
    | .square =>
      let u := if _ : nd.a < i then evalDagNat dag x nd.a else 0
      let u' := if _ : nd.a < i then evalDagNat dag y nd.a else 0
      let su := if _ : nd.a < i then slopeDagNat dag selIdx x y nd.a c else 0
      (u' + u) * su
  else 0
termination_by i

/-- Exact algebraic slope `S_c(i; x, y)` on `Fin dag.nNodes`. -/
noncomputable def slopeDag (dag : SlvsDag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (x y : VecC dag.nVars) (i : Fin dag.nNodes) (c : Fin m) : CReal :=
  slopeDagNat dag selIdx x y i.val c

end

/-! ### Algebraic Slope & Derivative Identities -/

private theorem cSqrt_pos_of_pos {u : CReal} (hu : (0 : CReal) < u) : (0 : CReal) < cSqrt u := by
  have hnn := cSqrt_nonneg u
  refine ⟨hnn, fun h0 => ?_⟩
  have hsq := cSqrt_mul_self hu.1
  rw [← h0, CReal.zero_mul] at hsq
  exact hu.2 hsq

private theorem cSqrt_sub_identity {u u' : CReal} (hu : (0 : CReal) < u) (hu' : (0 : CReal) < u') :
    cSqrt u' - cSqrt u = (u' - u) / (cSqrt u' + cSqrt u) := by
  have hs : (0 : CReal) < cSqrt u' + cSqrt u := by
    have h1 := cSqrt_pos_of_pos hu; have h2 := cSqrt_pos_of_pos hu'; grind
  have hne : cSqrt u' + cSqrt u ≠ 0 := hs.2.symm
  have hdiff : (cSqrt u' - cSqrt u) * (cSqrt u' + cSqrt u) = u' - u := by
    have h1 := cSqrt_mul_self hu.1
    have h2 := cSqrt_mul_self hu'.1
    calc
      (cSqrt u' - cSqrt u) * (cSqrt u' + cSqrt u)
          = cSqrt u' * cSqrt u' - cSqrt u * cSqrt u := by grind
      _ = u' - u := by rw [h2, h1]
  have hmul := congrArg (· * (cSqrt u' + cSqrt u)⁻¹) hdiff
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one, ← CReal.div_eq_mul_inv] at hmul
  exact hmul

private theorem div_sub_identity {u u' v v' : CReal} (hv : v ≠ 0) (hv' : v' ≠ 0) :
    u' / v' - u / v = (v * (u' - u) - u * (v' - v)) / (v * v') := by
  have hvv' : v * v' ≠ 0 := fun h0 =>
    (CReal.mul_eq_zero_iff.mp h0).elim hv hv'
  have hmul : (u' / v' - u / v) * (v * v') = v * (u' - u) - u * (v' - v) := by
    rw [CReal.sub_mul, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
    have h1 : u' * v'⁻¹ * (v * v') = u' * v := by
      calc
        u' * v'⁻¹ * (v * v') = u' * v * (v'⁻¹ * v') := by grind
        _ = u' * v := by rw [CReal.inv_mul_cancel hv', CReal.mul_one]
    have h2 : u * v⁻¹ * (v * v') = u * v' := by
      calc
        u * v⁻¹ * (v * v') = u * v' * (v⁻¹ * v) := by grind
        _ = u * v' := by rw [CReal.inv_mul_cancel hv, CReal.mul_one]
    rw [h1, h2]; grind
  have h := congrArg (· * (v * v')⁻¹) hmul
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hvv', CReal.mul_one, ← CReal.div_eq_mul_inv] at h
  exact h

public section

theorem dagDomainOk_of_strict {dag : SlvsDag} {x : VecC dag.nVars}
    (h : DagStrictDomainOk dag x) : DagDomainOk dag x := by
  intro i
  have hi := h i
  cases hop : (dag.nodes i).op <;> simp [hop] at hi ⊢
  · exact hi
  · intro ha; exact (hi ha).1

/-- Diagonal slope equals exact forward-mode derivative: `slopeDag (x, x) = derivDag x`. -/
theorem dag_slope_diag_eq_deriv (dag : SlvsDag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (x : VecC dag.nVars) (i : Fin dag.nNodes) (c : Fin m) :
    slopeDag dag selIdx x x i c = derivDag dag selIdx x i c := by
  have aux : ∀ k : Nat, slopeDagNat dag selIdx x x k c = derivDagNat dag selIdx x k c := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rw [slopeDagNat, derivDagNat]
      by_cases hk : k < dag.nNodes
      · simp only [hk, ↓reduceDIte]
        have hsub : ∀ idx : Nat,
            (if _ : idx < k then slopeDagNat dag selIdx x x idx c else 0) =
            (if _ : idx < k then derivDagNat dag selIdx x idx c else 0) := fun idx => by
          by_cases h : idx < k
          · simp only [h, ↓reduceDIte]; exact ih idx h
          · simp only [h, ↓reduceDIte]
        cases (dag.nodes ⟨k, hk⟩).op <;> simp [hsub]
      · simp only [hk, ↓reduceDIte]
  exact aux i.val

/-- Active partial derivative coincides with the corresponding column of the full Jacobian. -/
theorem derivDag_eq_fullDerivDag (dag : SlvsDag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (x : VecC dag.nVars) (i : Fin dag.nNodes) (c : Fin m) :
    derivDag dag selIdx x i c = fullDerivDag dag x i (selIdx c) := by
  have aux : ∀ k : Nat, derivDagNat dag selIdx x k c = derivDagNat dag id x k (selIdx c) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rw [derivDagNat, derivDagNat]
      by_cases hk : k < dag.nNodes
      · simp only [hk, ↓reduceDIte]
        have hsub : ∀ idx : Nat,
            (if _ : idx < k then derivDagNat dag selIdx x idx c else 0) =
            (if _ : idx < k then derivDagNat dag id x idx (selIdx c) else 0) := fun idx => by
          by_cases h : idx < k
          · simp only [h, ↓reduceDIte]; exact ih idx h
          · simp only [h, ↓reduceDIte]
        cases (dag.nodes ⟨k, hk⟩).op <;> simp [hsub]
      · simp only [hk, ↓reduceDIte]
  exact aux i.val

/-- **Exact 9-Op Algebraic Slope Identity**: for any valid `SlvsDag`, injective coordinate
selection `selIdx`, and `x, y : VecC nVars` agreeing outside `range(selIdx)` with strict
domain validity at `x` and `y`,
`evalDag dag y i - evalDag dag x i =`
`  ∑_c slopeDag dag selIdx x y i c * (y (selIdx c) - x (selIdx c))`. -/
theorem dag_slope_identity (dag : SlvsDag) (hValid : SlvsDagValid dag)
    {m : Nat} (selIdx : Fin m → Fin dag.nVars) (hInj : Function.Injective selIdx)
    {x y : VecC dag.nVars}
    (hAgree : ∀ k : Fin dag.nVars, (¬ ∃ c : Fin m, selIdx c = k) → y k = x k)
    (hDomX : DagStrictDomainOk dag x) (hDomY : DagStrictDomainOk dag y)
    (i : Fin dag.nNodes) :
    evalDag dag y i - evalDag dag x i =
      finSumC (fun c : Fin m => slopeDag dag selIdx x y i c * (y (selIdx c) - x (selIdx c))) := by
  have hMulLin : ∀ a b c d e : CReal, (a * b + c * d) * e = a * (b * e) + c * (d * e) := by
    intro a b c d e; grind
  have hDivLin : ∀ u v v' su sv d : CReal,
      (v * su - u * sv) / (v * v') * d = (v * v')⁻¹ * (v * (su * d) - u * (sv * d)) := by
    intro u v v' su sv d; rw [CReal.div_eq_mul_inv]; grind
  have hSqrtLin : ∀ s su d : CReal, su / s * d = s⁻¹ * (su * d) := by
    intro s su d; rw [CReal.div_eq_mul_inv]; grind
  have hSqLin : ∀ u u' su d : CReal, (u' + u) * su * d = (u' + u) * (su * d) := by
    intro u u' su d; grind
  have aux : ∀ (k : Nat) (hk : k < dag.nNodes),
      evalDagNat dag y k - evalDagNat dag x k =
        finSumC (fun c : Fin m =>
          slopeDagNat dag selIdx x y k c * (y (selIdx c) - x (selIdx c))) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hv := hValid ⟨k, hk⟩
      have hdx := hDomX ⟨k, hk⟩
      have hdy := hDomY ⟨k, hk⟩
      conv => lhs; arg 1; rw [evalDagNat]
      conv => lhs; arg 2; rw [evalDagNat]
      simp only [hk, ↓reduceDIte]
      have hslope : ∀ c : Fin m, slopeDagNat dag selIdx x y k c =
          let nd := dag.nodes ⟨k, hk⟩
          match nd.op with
          | .const  => 0
          | .param  => if ha : nd.a < dag.nVars then
              (if selIdx c = ⟨nd.a, ha⟩ then 1 else 0) else 0
          | .add    => (if _ : nd.a < k then slopeDagNat dag selIdx x y nd.a c else 0) +
                       (if _ : nd.b < k then slopeDagNat dag selIdx x y nd.b c else 0)
          | .sub    => (if _ : nd.a < k then slopeDagNat dag selIdx x y nd.a c else 0) -
                       (if _ : nd.b < k then slopeDagNat dag selIdx x y nd.b c else 0)
          | .mul    =>
            let u := if _ : nd.a < k then evalDagNat dag x nd.a else 0
            let v' := if _ : nd.b < k then evalDagNat dag y nd.b else 0
            let su := if _ : nd.a < k then slopeDagNat dag selIdx x y nd.a c else 0
            let sv := if _ : nd.b < k then slopeDagNat dag selIdx x y nd.b c else 0
            v' * su + u * sv
          | .div    =>
            let u := if _ : nd.a < k then evalDagNat dag x nd.a else 0
            let v := if _ : nd.b < k then evalDagNat dag x nd.b else 0
            let v' := if _ : nd.b < k then evalDagNat dag y nd.b else 0
            let su := if _ : nd.a < k then slopeDagNat dag selIdx x y nd.a c else 0
            let sv := if _ : nd.b < k then slopeDagNat dag selIdx x y nd.b c else 0
            (v * su - u * sv) / (v * v')
          | .neg    => -(if _ : nd.a < k then slopeDagNat dag selIdx x y nd.a c else 0)
          | .sqrt   =>
            let u := if _ : nd.a < k then evalDagNat dag x nd.a else 0
            let u' := if _ : nd.a < k then evalDagNat dag y nd.a else 0
            let su := if _ : nd.a < k then slopeDagNat dag selIdx x y nd.a c else 0
            su / (cSqrt u' + cSqrt u)
          | .square =>
            let u := if _ : nd.a < k then evalDagNat dag x nd.a else 0
            let u' := if _ : nd.a < k then evalDagNat dag y nd.a else 0
            let su := if _ : nd.a < k then slopeDagNat dag selIdx x y nd.a c else 0
            (u' + u) * su := fun c => by rw [slopeDagNat]; simp only [hk, ↓reduceDIte]; rfl
      rw [finSumC_congr fun c => by rw [hslope c]]
      cases hop : (dag.nodes ⟨k, hk⟩).op <;> simp only [hop] at hv hdx hdy ⊢
      · -- const
        rw [finSumC_congr fun c => CReal.zero_mul _, finSumC_zero, CReal.sub_self]
      · -- param
        have ha : (dag.nodes ⟨k, hk⟩).a < dag.nVars := hv
        simp only [ha, ↓reduceDIte]
        by_cases hex : ∃ c0 : Fin m, selIdx c0 = ⟨(dag.nodes ⟨k, hk⟩).a, ha⟩
        · obtain ⟨c0, hc0⟩ := hex
          rw [finSumC_congr
            (g := fun c => if c = c0 then
              y ⟨(dag.nodes ⟨k, hk⟩).a, ha⟩ - x ⟨(dag.nodes ⟨k, hk⟩).a, ha⟩ else 0) fun c => by
            by_cases hc : c = c0
            · subst hc; simp only [hc0, ↓reduceIte, CReal.one_mul]
            · have hne : selIdx c ≠ ⟨(dag.nodes ⟨k, hk⟩).a, ha⟩ :=
                fun heq => hc (hInj (heq.trans hc0.symm))
              simp only [hc, hne, ↓reduceIte, CReal.zero_mul]]
          rw [finSumC_ite_eq]
        · have hyx := hAgree ⟨(dag.nodes ⟨k, hk⟩).a, ha⟩ hex
          rw [hyx, CReal.sub_self]
          rw [finSumC_congr (g := fun _ => (0 : CReal)) fun c => by
            have hne : selIdx c ≠ ⟨(dag.nodes ⟨k, hk⟩).a, ha⟩ := fun heq => hex ⟨c, heq⟩
            simp only [hne, ↓reduceIte, CReal.zero_mul], finSumC_zero]
      · -- add
        obtain ⟨ha, hb⟩ := hv
        simp only [ha, hb, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        have ihb := ih _ hb (Nat.lt_trans hb hk)
        rw [finSumC_congr (fun c => CReal.add_mul ..), finSumC_add, ← iha, ← ihb]
        clear ih hValid hAgree hDomX hDomY hslope; grind
      · -- sub
        obtain ⟨ha, hb⟩ := hv
        simp only [ha, hb, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        have ihb := ih _ hb (Nat.lt_trans hb hk)
        rw [finSumC_congr (fun c => CReal.sub_mul ..), finSumC_sub, ← iha, ← ihb]
        clear ih hValid hAgree hDomX hDomY hslope; grind
      · -- mul
        obtain ⟨ha, hb⟩ := hv
        simp only [ha, hb, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        have ihb := ih _ hb (Nat.lt_trans hb hk)
        rw [finSumC_congr (fun c => hMulLin _ _ _ _ _),
          finSumC_add, finSumC_mul_left, finSumC_mul_left, ← iha, ← ihb]
        clear ih hValid hAgree hDomX hDomY hslope; grind
      · -- div
        obtain ⟨ha, hb⟩ := hv
        simp only [ha, hb, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        have ihb := ih _ hb (Nat.lt_trans hb hk)
        have hbn : (dag.nodes ⟨k, hk⟩).b < dag.nNodes := Nat.lt_trans hb hk
        have hvx : evalDagNat dag x (dag.nodes ⟨k, hk⟩).b ≠ 0 := hdx hbn
        have hvy : evalDagNat dag y (dag.nodes ⟨k, hk⟩).b ≠ 0 := hdy hbn
        rw [div_sub_identity hvx hvy]
        rw [finSumC_congr (fun c => hDivLin _ _ _ _ _ _),
          finSumC_mul_left, finSumC_sub, finSumC_mul_left, finSumC_mul_left, ← iha, ← ihb]
        rw [CReal.div_eq_mul_inv, CReal.mul_comm]
      · -- neg
        have ha : (dag.nodes ⟨k, hk⟩).a < k := hv
        simp only [ha, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        rw [finSumC_congr (fun c => CReal.neg_mul ..), finSumC_neg, ← iha]
        clear ih hValid hAgree hDomX hDomY hslope; grind
      · -- sqrt
        have ha : (dag.nodes ⟨k, hk⟩).a < k := hv
        simp only [ha, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        have han : (dag.nodes ⟨k, hk⟩).a < dag.nNodes := Nat.lt_trans ha hk
        have hux : (0 : CReal) < evalDagNat dag x (dag.nodes ⟨k, hk⟩).a := hdx han
        have huy : (0 : CReal) < evalDagNat dag y (dag.nodes ⟨k, hk⟩).a := hdy han
        rw [cSqrt_sub_identity hux huy]
        rw [finSumC_congr (fun c => hSqrtLin _ _ _),
          finSumC_mul_left, ← iha, CReal.div_eq_mul_inv, CReal.mul_comm]
      · -- square
        have ha : (dag.nodes ⟨k, hk⟩).a < k := hv
        simp only [ha, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        rw [finSumC_congr (fun c => hSqLin _ _ _ _), finSumC_mul_left, ← iha]
        clear ih hValid hAgree hDomX hDomY hslope; grind
  exact aux i.val i.isLt

end

/-! ## 2. Interval Enclosure Model (`KrawIv`, `RatBall` Bridge, `DagValIvOk`, `DagSlopeIvOk`) -/

@[expose] public section

/-- Rational closed interval `[lo, hi]`. -/
structure KrawIv where
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr, Inhabited

/-- Exact `CReal` membership `lo ≤ x ≤ hi`. -/
def CReal.inIv (x : CReal) (iv : KrawIv) : Prop :=
  CReal.ofRat iv.lo ≤ x ∧ x ≤ CReal.ofRat iv.hi

/-- Exact conversion from `Flint.Ref.RatBall` (`[mid - rad, mid + rad]`) to `KrawIv`. -/
def KrawIv.ofRatBall (b : RatBall) : KrawIv := ⟨b.mid - b.rad, b.mid + b.rad⟩

/-- Point interval `[q, q]`. -/
def KrawIv.point (q : Rat) : KrawIv := ⟨q, q⟩

/-- Upper bound `max(|lo|, |hi|)` on `|x|` for `x ∈ [lo, hi]`. -/
def KrawIv.absMax (iv : KrawIv) : Rat := max iv.lo.abs iv.hi.abs

/-- Exact interval negation `[-hi, -lo]`. -/
def KrawIv.neg (iv : KrawIv) : KrawIv := ⟨-iv.hi, -iv.lo⟩

/-- Exact interval addition `[a.lo + b.lo, a.hi + b.hi]`. -/
def KrawIv.add (a b : KrawIv) : KrawIv := ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Exact interval subtraction `[a.lo - b.hi, a.hi - b.lo]`. -/
def KrawIv.sub (a b : KrawIv) : KrawIv := ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- Exact interval multiplication `[min(ll, lh, hl, hh), max(ll, lh, hl, hh)]`. -/
noncomputable def KrawIv.mul (a b : KrawIv) : KrawIv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

/-- Sound interval widening `a ⊆ b`. -/
def KrawIv.subIv (a b : KrawIv) : Prop := b.lo ≤ a.lo ∧ a.hi ≤ b.hi

/-- Soundness predicate for any outward-rounded forward interval evaluator `valIv`
(covers pure `KrawIv`, `iv64`, and `SlvsBall`/`RatBall` checkers uniformly). -/
def DagValIvOk (dag : SlvsDag) (xIv : Fin dag.nVars → KrawIv)
    (valIv : Fin dag.nNodes → KrawIv) : Prop :=
  ∀ i : Fin dag.nNodes,
    let nd := dag.nodes i
    match nd.op with
    | .const  => ∀ h : nd.a < dag.nConsts, CReal.inIv (CReal.ofRat (dag.consts ⟨nd.a, h⟩)) (valIv i)
    | .param  => ∀ h : nd.a < dag.nVars, ∀ v : CReal,
        CReal.inIv v (xIv ⟨nd.a, h⟩) → CReal.inIv v (valIv i)
    | .add    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (u v : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
        CReal.inIv (u + v) (valIv i)
    | .sub    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (u v : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
        CReal.inIv (u - v) (valIv i)
    | .mul    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (u v : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
        CReal.inIv (u * v) (valIv i)
    | .div    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes),
        ((0 : Rat) < (valIv ⟨nd.b, hb⟩).lo ∨ (valIv ⟨nd.b, hb⟩).hi < 0) ∧
        ∀ u v : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
          CReal.inIv (u / v) (valIv i)
    | .neg    => ∀ (ha : nd.a < dag.nNodes) (u : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (-u) (valIv i)
    | .sqrt   => ∀ (ha : nd.a < dag.nNodes),
        (0 : Rat) ≤ (valIv ⟨nd.a, ha⟩).lo ∧
        ∀ u : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cSqrt u) (valIv i)
    | .square => ∀ (ha : nd.a < dag.nNodes) (u : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (u * u) (valIv i)

/-- Strict forward interval soundness (`0 < lo` on every `sqrt` argument, ensuring strict
domain validity for derivatives & slopes). -/
def DagStrictValIvOk (dag : SlvsDag) (xIv : Fin dag.nVars → KrawIv)
    (valIv : Fin dag.nNodes → KrawIv) : Prop :=
  DagValIvOk dag xIv valIv ∧
  ∀ i : Fin dag.nNodes, (dag.nodes i).op = .sqrt →
    ∀ ha : (dag.nodes i).a < dag.nNodes, (0 : Rat) < (valIv ⟨(dag.nodes i).a, ha⟩).lo

/-- Soundness predicate for any outward-rounded forward-mode interval-slope evaluator `slopeIv`. -/
def DagSlopeIvOk (dag : SlvsDag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (valIv : Fin dag.nNodes → KrawIv)
    (slopeIv : Fin dag.nNodes → Fin m → KrawIv) : Prop :=
  ∀ (i : Fin dag.nNodes) (c : Fin m),
    let nd := dag.nodes i
    match nd.op with
    | .const  => CReal.inIv (0 : CReal) (slopeIv i c)
    | .param  => ∀ ha : nd.a < dag.nVars,
        CReal.inIv (if selIdx c = ⟨nd.a, ha⟩ then (1 : CReal) else 0) (slopeIv i c)
    | .add    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (su sv : CReal),
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) → CReal.inIv sv (slopeIv ⟨nd.b, hb⟩ c) →
        CReal.inIv (su + sv) (slopeIv i c)
    | .sub    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (su sv : CReal),
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) → CReal.inIv sv (slopeIv ⟨nd.b, hb⟩ c) →
        CReal.inIv (su - sv) (slopeIv i c)
    | .mul    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (u v' su sv : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v' (valIv ⟨nd.b, hb⟩) →
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) → CReal.inIv sv (slopeIv ⟨nd.b, hb⟩ c) →
        CReal.inIv (v' * su + u * sv) (slopeIv i c)
    | .div    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (u v v' su sv : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) →
        CReal.inIv v (valIv ⟨nd.b, hb⟩) → CReal.inIv v' (valIv ⟨nd.b, hb⟩) →
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) → CReal.inIv sv (slopeIv ⟨nd.b, hb⟩ c) →
        CReal.inIv ((v * su - u * sv) / (v * v')) (slopeIv i c)
    | .neg    => ∀ (ha : nd.a < dag.nNodes) (su : CReal),
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) → CReal.inIv (-su) (slopeIv i c)
    | .sqrt   => ∀ (ha : nd.a < dag.nNodes) (u u' su : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) →
        CReal.inIv (su / (cSqrt u' + cSqrt u)) (slopeIv i c)
    | .square => ∀ (ha : nd.a < dag.nNodes) (u u' su : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) →
        CReal.inIv ((u' + u) * su) (slopeIv i c)

end

public section

theorem CReal.inIv_ofRatBall {x : CReal} {b : RatBall} :
    CReal.inIv x (KrawIv.ofRatBall b) ↔ CReal.inBall x b := Iff.rfl

theorem CReal.inIv_point (q : Rat) : CReal.inIv (CReal.ofRat q) (KrawIv.point q) :=
  ⟨CReal.le_refl _, CReal.le_refl _⟩

theorem CReal.inIv_widen {x : CReal} {a b : KrawIv}
    (hx : CReal.inIv x a) (hsub : KrawIv.subIv a b) :
    CReal.inIv x b :=
  ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hsub.1) hx.1,
   CReal.le_trans hx.2 ((CReal.ofRat_le_iff _ _).mpr hsub.2)⟩

theorem KrawIv.absMax_nonneg (iv : KrawIv) : (0 : Rat) ≤ iv.absMax := by
  unfold KrawIv.absMax
  have h1 : (0 : Rat) ≤ iv.lo.abs := Rat.abs_nonneg
  grind

theorem cAbs_le_of_inIv {x : CReal} {iv : KrawIv} (hx : CReal.inIv x iv) :
    cAbs x ≤ CReal.ofRat iv.absMax := by
  rw [cAbs_le_iff]
  have hlo : -iv.absMax ≤ iv.lo := by
    unfold KrawIv.absMax Rat.abs; split <;> split <;> grind
  have hhi : iv.hi ≤ iv.absMax := by
    unfold KrawIv.absMax Rat.abs; split <;> split <;> grind
  have hloC : -CReal.ofRat iv.absMax ≤ CReal.ofRat iv.lo := by
    rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr hlo
  have hhiC : CReal.ofRat iv.hi ≤ CReal.ofRat iv.absMax :=
    (CReal.ofRat_le_iff _ _).mpr hhi
  exact ⟨CReal.le_trans hloC hx.1, CReal.le_trans hx.2 hhiC⟩

theorem CReal.inIv_neg {x : CReal} {iv : KrawIv} (hx : CReal.inIv x iv) :
    CReal.inIv (-x) iv.neg := by
  unfold CReal.inIv at hx ⊢; unfold KrawIv.neg
  rw [CReal.ofRat_neg, CReal.ofRat_neg]; grind

theorem CReal.inIv_add {x y : CReal} {a b : KrawIv}
    (hx : CReal.inIv x a) (hy : CReal.inIv y b) : CReal.inIv (x + y) (a.add b) := by
  unfold CReal.inIv at hx hy ⊢; unfold KrawIv.add
  rw [CReal.ofRat_add, CReal.ofRat_add]; grind

theorem CReal.inIv_sub {x y : CReal} {a b : KrawIv}
    (hx : CReal.inIv x a) (hy : CReal.inIv y b) : CReal.inIv (x - y) (a.sub b) := by
  unfold CReal.inIv at hx hy ⊢; unfold KrawIv.sub
  rw [CReal.ofRat_sub, CReal.ofRat_sub]; grind

theorem CReal.inIv_mul {x y : CReal} {a b : KrawIv}
    (hx : CReal.inIv x a) (hy : CReal.inIv y b) : CReal.inIv (x * y) (a.mul b) := by
  have hProd : ∀ (u v l1 h1 l2 h2 : CReal),
      l1 ≤ u → u ≤ h1 → l2 ≤ v → v ≤ h2 →
      ∃ lo hi : CReal, (lo = l1 * l2 ∨ lo = l1 * h2 ∨ lo = h1 * l2 ∨ lo = h1 * h2) ∧
        (hi = l1 * l2 ∨ hi = l1 * h2 ∨ hi = h1 * l2 ∨ hi = h1 * h2) ∧ lo ≤ u * v ∧ u * v ≤ hi := by
    intro u v l1 h1 l2 h2 hlu huh hlv hvh
    have hstep1 : (l1 * v ≤ u * v ∧ u * v ≤ h1 * v) ∨ (h1 * v ≤ u * v ∧ u * v ≤ l1 * v) := by
      rcases CReal.le_total 0 v with hv | hv
      · exact Or.inl ⟨CReal.mul_le_mul_of_nonneg_right hlu hv,
          CReal.mul_le_mul_of_nonneg_right huh hv⟩
      · have hnv : (0 : CReal) ≤ -v := by grind
        have h1' := CReal.mul_le_mul_of_nonneg_right hlu hnv
        have h2' := CReal.mul_le_mul_of_nonneg_right huh hnv
        exact Or.inr ⟨by grind, by grind⟩
    have hstepL : ∀ c : CReal, (c * l2 ≤ c * v ∧ c * v ≤ c * h2) ∨
        (c * h2 ≤ c * v ∧ c * v ≤ c * l2) := fun c => by
      rcases CReal.le_total 0 c with hc | hc
      · exact Or.inl ⟨CReal.mul_le_mul_of_nonneg_left hlv hc,
          CReal.mul_le_mul_of_nonneg_left hvh hc⟩
      · have hnc : (0 : CReal) ≤ -c := by grind
        have h1' := CReal.mul_le_mul_of_nonneg_left hlv hnc
        have h2' := CReal.mul_le_mul_of_nonneg_left hvh hnc
        exact Or.inr ⟨by grind, by grind⟩
    rcases hstep1 with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
    · rcases hstepL l1 with ⟨hl, _⟩ | ⟨hl, _⟩ <;> rcases hstepL h1 with ⟨_, hh⟩ | ⟨_, hh⟩
      · exact ⟨l1 * l2, h1 * h2, Or.inl rfl, Or.inr (Or.inr (Or.inr rfl)),
          CReal.le_trans hl hs1, CReal.le_trans hs2 hh⟩
      · exact ⟨l1 * l2, h1 * l2, Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)),
          CReal.le_trans hl hs1, CReal.le_trans hs2 hh⟩
      · exact ⟨l1 * h2, h1 * h2, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl)),
          CReal.le_trans hl hs1, CReal.le_trans hs2 hh⟩
      · exact ⟨l1 * h2, h1 * l2, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
          CReal.le_trans hl hs1, CReal.le_trans hs2 hh⟩
    · rcases hstepL h1 with ⟨hl, _⟩ | ⟨hl, _⟩ <;> rcases hstepL l1 with ⟨_, hh⟩ | ⟨_, hh⟩
      · exact ⟨h1 * l2, l1 * h2, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl),
          CReal.le_trans hl hs1, CReal.le_trans hs2 hh⟩
      · exact ⟨h1 * l2, l1 * l2, Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl,
          CReal.le_trans hl hs1, CReal.le_trans hs2 hh⟩
      · exact ⟨h1 * h2, l1 * h2, Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inl rfl),
          CReal.le_trans hl hs1, CReal.le_trans hs2 hh⟩
      · exact ⟨h1 * h2, l1 * l2, Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl,
          CReal.le_trans hl hs1, CReal.le_trans hs2 hh⟩
  obtain ⟨lo, hi, hlo, hhi, h1, h2⟩ := hProd x y _ _ _ _ hx.1 hx.2 hy.1 hy.2
  have hLoBound : CReal.ofRat (a.mul b).lo ≤ lo := by
    unfold KrawIv.mul
    rcases hlo with rfl | rfl | rfl | rfl <;> rw [← CReal.ofRat_mul] <;>
      exact (CReal.ofRat_le_iff _ _).mpr (by grind)
  have hHiBound : hi ≤ CReal.ofRat (a.mul b).hi := by
    unfold KrawIv.mul
    rcases hhi with rfl | rfl | rfl | rfl <;> rw [← CReal.ofRat_mul] <;>
      exact (CReal.ofRat_le_iff _ _).mpr (by grind)
  exact ⟨CReal.le_trans hLoBound h1, CReal.le_trans h2 hHiBound⟩

/-- Soundness of forward interval evaluation on a valid `SlvsDag`. -/
theorem dag_iv_eval_sound (dag : SlvsDag) (hValid : SlvsDagValid dag)
    (xIv : Fin dag.nVars → KrawIv) (valIv : Fin dag.nNodes → KrawIv)
    (hIv : DagValIvOk dag xIv valIv) {x : VecC dag.nVars}
    (hx : ∀ k : Fin dag.nVars, CReal.inIv (x k) (xIv k)) :
    DagDomainOk dag x ∧ ∀ i : Fin dag.nNodes, CReal.inIv (evalDag dag x i) (valIv i) := by
  have hEval : ∀ (k : Nat) (hk : k < dag.nNodes),
      CReal.inIv (evalDagNat dag x k) (valIv ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hv := hValid ⟨k, hk⟩
      have hi := hIv ⟨k, hk⟩
      rw [evalDagNat]; simp only [hk, ↓reduceDIte]
      cases hop : (dag.nodes ⟨k, hk⟩).op <;> simp only [hop] at hv hi ⊢
      · simp only [hv, ↓reduceDIte]; exact hi hv
      · simp only [hv, ↓reduceDIte]; exact hi hv (x ⟨(dag.nodes ⟨k, hk⟩).a, hv⟩) (hx _)
      · obtain ⟨ha, hb⟩ := hv; simp only [ha, hb, ↓reduceDIte]
        exact hi (Nat.lt_trans ha hk) (Nat.lt_trans hb hk) _ _
          (ih _ ha (Nat.lt_trans ha hk)) (ih _ hb (Nat.lt_trans hb hk))
      · obtain ⟨ha, hb⟩ := hv; simp only [ha, hb, ↓reduceDIte]
        exact hi (Nat.lt_trans ha hk) (Nat.lt_trans hb hk) _ _
          (ih _ ha (Nat.lt_trans ha hk)) (ih _ hb (Nat.lt_trans hb hk))
      · obtain ⟨ha, hb⟩ := hv; simp only [ha, hb, ↓reduceDIte]
        exact hi (Nat.lt_trans ha hk) (Nat.lt_trans hb hk) _ _
          (ih _ ha (Nat.lt_trans ha hk)) (ih _ hb (Nat.lt_trans hb hk))
      · obtain ⟨ha, hb⟩ := hv; simp only [ha, hb, ↓reduceDIte]
        exact (hi (Nat.lt_trans ha hk) (Nat.lt_trans hb hk)).2 _ _
          (ih _ ha (Nat.lt_trans ha hk)) (ih _ hb (Nat.lt_trans hb hk))
      · simp only [hv, ↓reduceDIte]
        exact hi (Nat.lt_trans hv hk) _ (ih _ hv (Nat.lt_trans hv hk))
      · simp only [hv, ↓reduceDIte]
        exact (hi (Nat.lt_trans hv hk)).2 _ (ih _ hv (Nat.lt_trans hv hk))
      · simp only [hv, ↓reduceDIte]
        exact hi (Nat.lt_trans hv hk) _ (ih _ hv (Nat.lt_trans hv hk))
  refine ⟨fun i => ?_, fun i => hEval i.val i.isLt⟩
  have hv := hValid i
  have hi := hIv i
  cases hop : (dag.nodes i).op <;> simp only [hop] at hv hi ⊢
  · intro hb
    have hnz := (hi (Nat.lt_trans hv.1 i.isLt) hb).1
    have hmem := hEval _ hb
    rcases hnz with hpos | hneg
    · have h0 : (0 : CReal) < CReal.ofRat (valIv ⟨(dag.nodes i).b, hb⟩).lo :=
        (CReal.ofRat_lt_iff 0 _).mpr hpos
      have h1 := hmem.1; change evalDagNat dag x (dag.nodes i).b ≠ 0
      clear hValid hIv hx hEval hv hi; grind
    · have h0 : CReal.ofRat (valIv ⟨(dag.nodes i).b, hb⟩).hi < (0 : CReal) :=
        (CReal.ofRat_lt_iff _ 0).mpr hneg
      have h2 := hmem.2; change evalDagNat dag x (dag.nodes i).b ≠ 0
      clear hValid hIv hx hEval hv hi; grind
  · intro ha
    have hnn : (0 : CReal) ≤ CReal.ofRat (valIv ⟨(dag.nodes i).a, ha⟩).lo :=
      (CReal.ofRat_le_iff 0 _).mpr (hi ha).1
    exact CReal.le_trans hnn (hEval _ ha).1

/-- Strict forward interval soundness (also guarantees `DagStrictDomainOk`). -/
theorem dag_iv_strict_eval_sound (dag : SlvsDag) (hValid : SlvsDagValid dag)
    (xIv : Fin dag.nVars → KrawIv) (valIv : Fin dag.nNodes → KrawIv)
    (hIv : DagStrictValIvOk dag xIv valIv) {x : VecC dag.nVars}
    (hx : ∀ k : Fin dag.nVars, CReal.inIv (x k) (xIv k)) :
    DagStrictDomainOk dag x ∧ ∀ i : Fin dag.nNodes, CReal.inIv (evalDag dag x i) (valIv i) := by
  obtain ⟨hDom, hVal⟩ := dag_iv_eval_sound dag hValid xIv valIv hIv.1 hx
  refine ⟨fun i => ?_, hVal⟩
  have hdi := hDom i
  cases hop : (dag.nodes i).op <;> simp only [hop] at hdi ⊢
  · exact hdi
  · intro ha
    have hpos : (0 : CReal) < CReal.ofRat (valIv ⟨(dag.nodes i).a, ha⟩).lo :=
      (CReal.ofRat_lt_iff 0 _).mpr (hIv.2 i hop ha)
    have hmem := (hVal ⟨(dag.nodes i).a, ha⟩).1
    clear hValid hIv hx hDom hVal; grind

/-- Soundness of forward-mode interval slopes (encloses BOTH exact slopes `slopeDag` for all
pairs `x, y ∈ [X]` AND exact derivatives `derivDag` at every `y ∈ [X]`). -/
theorem dag_iv_slope_sound (dag : SlvsDag) (hValid : SlvsDagValid dag)
    {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (xIv : Fin dag.nVars → KrawIv) (valIv : Fin dag.nNodes → KrawIv)
    (slopeIv : Fin dag.nNodes → Fin m → KrawIv)
    (hValIv : DagStrictValIvOk dag xIv valIv)
    (hSlopeIv : DagSlopeIvOk dag selIdx valIv slopeIv)
    {x y : VecC dag.nVars}
    (hx : ∀ k : Fin dag.nVars, CReal.inIv (x k) (xIv k))
    (hy : ∀ k : Fin dag.nVars, CReal.inIv (y k) (xIv k)) :
    ∀ (i : Fin dag.nNodes) (c : Fin m),
      CReal.inIv (slopeDag dag selIdx x y i c) (slopeIv i c) ∧
      CReal.inIv (derivDag dag selIdx y i c) (slopeIv i c) := by
  have hPair : ∀ (a b : VecC dag.nVars),
      (∀ k, CReal.inIv (a k) (xIv k)) → (∀ k, CReal.inIv (b k) (xIv k)) →
      ∀ (i : Fin dag.nNodes) (c : Fin m),
        CReal.inIv (slopeDag dag selIdx a b i c) (slopeIv i c) := by
    intro a b haIv hbIv i c
    have hVa := (dag_iv_strict_eval_sound dag hValid xIv valIv hValIv haIv).2
    have hVb := (dag_iv_strict_eval_sound dag hValid xIv valIv hValIv hbIv).2
    have aux : ∀ (k : Nat) (hk : k < dag.nNodes),
        CReal.inIv (slopeDagNat dag selIdx a b k c) (slopeIv ⟨k, hk⟩ c) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        have hv := hValid ⟨k, hk⟩
        have hs := hSlopeIv ⟨k, hk⟩ c
        rw [slopeDagNat]; simp only [hk, ↓reduceDIte]
        cases hop : (dag.nodes ⟨k, hk⟩).op <;> simp only [hop] at hv hs ⊢
        · exact hs
        · simp only [hv, ↓reduceDIte]; exact hs hv
        · obtain ⟨ha, hb⟩ := hv; simp only [ha, hb, ↓reduceDIte]
          exact hs (Nat.lt_trans ha hk) (Nat.lt_trans hb hk) _ _
            (ih _ ha (Nat.lt_trans ha hk)) (ih _ hb (Nat.lt_trans hb hk))
        · obtain ⟨ha, hb⟩ := hv; simp only [ha, hb, ↓reduceDIte]
          exact hs (Nat.lt_trans ha hk) (Nat.lt_trans hb hk) _ _
            (ih _ ha (Nat.lt_trans ha hk)) (ih _ hb (Nat.lt_trans hb hk))
        · obtain ⟨ha, hb⟩ := hv; simp only [ha, hb, ↓reduceDIte]
          exact hs (Nat.lt_trans ha hk) (Nat.lt_trans hb hk) _ _ _ _
            (hVa ⟨_, Nat.lt_trans ha hk⟩) (hVb ⟨_, Nat.lt_trans hb hk⟩)
            (ih _ ha (Nat.lt_trans ha hk)) (ih _ hb (Nat.lt_trans hb hk))
        · obtain ⟨ha, hb⟩ := hv; simp only [ha, hb, ↓reduceDIte]
          exact hs (Nat.lt_trans ha hk) (Nat.lt_trans hb hk) _ _ _ _ _
            (hVa ⟨_, Nat.lt_trans ha hk⟩)
            (hVa ⟨_, Nat.lt_trans hb hk⟩) (hVb ⟨_, Nat.lt_trans hb hk⟩)
            (ih _ ha (Nat.lt_trans ha hk)) (ih _ hb (Nat.lt_trans hb hk))
        · simp only [hv, ↓reduceDIte]
          exact hs (Nat.lt_trans hv hk) _ (ih _ hv (Nat.lt_trans hv hk))
        · simp only [hv, ↓reduceDIte]
          exact hs (Nat.lt_trans hv hk) _ _ _
            (hVa ⟨_, Nat.lt_trans hv hk⟩) (hVb ⟨_, Nat.lt_trans hv hk⟩)
            (ih _ hv (Nat.lt_trans hv hk))
        · simp only [hv, ↓reduceDIte]
          exact hs (Nat.lt_trans hv hk) _ _ _
            (hVa ⟨_, Nat.lt_trans hv hk⟩) (hVb ⟨_, Nat.lt_trans hv hk⟩)
            (ih _ hv (Nat.lt_trans hv hk))
    exact aux i.val i.isLt
  intro i c
  refine ⟨hPair x y hx hy i c, ?_⟩
  rw [← dag_slope_diag_eq_deriv]
  exact hPair y y hy hy i c

end

/-! ## 3. Active Coordinate Embedding & Crown Jewel Krawczyk Soundness Theorem -/

@[expose] public section

/-- Replace active coordinates `freeIdx c` in base vector `xBase` with `y c`, keeping all
other coordinates fixed at `xBase k`. -/
noncomputable def embedActive {m n : Nat} (xBase : VecC n)
    (freeIdx : Fin m → Fin n) (y : VecC m) : VecC n :=
  fun k => open Classical in
    if h : ∃ c : Fin m, freeIdx c = k then y (Classical.choose h) else xBase k

end

public section

theorem embedActive_free {m n : Nat} (xBase : VecC n)
    {freeIdx : Fin m → Fin n} (hInj : Function.Injective freeIdx)
    (y : VecC m) (c : Fin m) :
    embedActive xBase freeIdx y (freeIdx c) = y c := by
  unfold embedActive
  have hex : ∃ c' : Fin m, freeIdx c' = freeIdx c := ⟨c, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg y (hInj (Classical.choose_spec hex))

theorem embedActive_fixed {m n : Nat} (xBase : VecC n)
    (freeIdx : Fin m → Fin n) (y : VecC m) {k : Fin n}
    (hFix : ¬ ∃ c : Fin m, freeIdx c = k) :
    embedActive xBase freeIdx y k = xBase k := by
  unfold embedActive; simp only [hFix, ↓reduceDIte]

theorem embedActive_self {m n : Nat} (xBase : VecC n)
    {freeIdx : Fin m → Fin n} (hInj : Function.Injective freeIdx) :
    embedActive xBase freeIdx (fun c => xBase (freeIdx c)) = xBase := by
  funext k
  by_cases hex : ∃ c : Fin m, freeIdx c = k
  · obtain ⟨c, rfl⟩ := hex; exact embedActive_free xBase hInj _ c
  · exact embedActive_fixed xBase freeIdx _ hex

/-- **Core Krawczyk Existence, Uniqueness, Regularity, & Exact `DOF = nVars - m` Theorem**:
holds for ANY base parameter assignment `xStar : VecC dag.nVars` (both rational candidates
and arbitrary `CReal` parameter realizations in `#certifyBox`!). -/
theorem krawczyk_core (dag : SlvsDag) (hValid : SlvsDagValid dag)
    {m : Nat} (eqRoots : Fin m → Fin dag.nNodes)
    (freeIdx : Fin m → Fin dag.nVars) (hInj : Function.Injective freeIdx)
    (xStar : VecC dag.nVars) (r : Fin m → Rat) (hr : ∀ c : Fin m, (0 : Rat) ≤ r c)
    (R : MatC m m)
    (wIv : Fin m → KrawIv)
    (JIv : Fin m → Fin m → KrawIv)
    (EIv : Fin m → Fin m → KrawIv)
    (κ : Rat) (hκ_lt : κ < 1)
    (hDom : ∀ y : VecC m, InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y →
      DagStrictDomainOk dag (embedActive xStar freeIdx y))
    (hW : ∀ row : Fin m, CReal.inIv
      (matVecMul R (fun i => evalDag dag xStar (eqRoots i)) row) (wIv row))
    (hJSlope : ∀ y1 y2 : VecC m,
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y1 →
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y2 →
      ∀ row col : Fin m,
        CReal.inIv
          (slopeDag dag freeIdx (embedActive xStar freeIdx y1)
            (embedActive xStar freeIdx y2) (eqRoots row) col)
          (JIv row col))
    (hE : ∀ M : MatC m m, (∀ row col, CReal.inIv (M row col) (JIv row col)) →
      ∀ row col, CReal.inIv (matSub (matId m) (matMul R M) row col) (EIv row col))
    (hContr : ∀ row : Fin m, finSumRat (fun col => (EIv row col).absMax) ≤ κ)
    (hInclHi : ∀ row : Fin m,
      (wIv row).hi + finSumRat (fun col => (EIv row col).absMax * r col) ≤ r row)
    (hInclLo : ∀ row : Fin m,
      -(wIv row).lo + finSumRat (fun col => (EIv row col).absMax * r col) ≤ r row) :
    let yStar : VecC m := fun c => xStar (freeIdx c)
    let rC : VecC m := fun c => CReal.ofRat (r c)
    let F : VecC m → VecC m := fun y row => evalDag dag (embedActive xStar freeIdx y) (eqRoots row)
    let J_y : VecC m → MatC m m := fun y row col =>
      derivDag dag freeIdx (embedActive xStar freeIdx y) (eqRoots row) col
    let J_full : VecC m → MatC m dag.nVars := fun y row k =>
      fullDerivDag dag (embedActive xStar freeIdx y) (eqRoots row) k
    -- (1) Existence & Uniqueness of exact root in `[Y]`
    (∃ y_exact : VecC m,
      (InBox yStar rC y_exact ∧ ∀ row : Fin m, F y_exact row = 0) ∧
      ∀ y' : VecC m, InBox yStar rC y' → (∀ row : Fin m, F y' row = 0) → y' = y_exact) ∧
    -- (2) Non-singularity of `J_y(y)` everywhere in `[Y]`
    (∀ y : VecC m, InBox yStar rC y →
      ∃ J_inv : MatC m m, matMul (J_y y) J_inv = matId m ∧ matMul J_inv (J_y y) = matId m) ∧
    -- (3) Two-sided invertibility of `R`
    (∃ R_inv : MatC m m, matMul R R_inv = matId m ∧ matMul R_inv R = matId m) ∧
    -- (4) Full row rank & exact `DOF = dag.nVars - m` everywhere in `[Y]`
    (∀ y : VecC m, InBox yStar rC y →
      (∀ b : VecC m, ∃ dx : VecC dag.nVars, matVecMul (J_full y) dx = b) ∧
      (∃ kerMap : VecC (dag.nVars - m) → VecC dag.nVars,
        (∀ dz, matVecMul (J_full y) (kerMap dz) = vecZero m) ∧
        (∀ dz, (fun k => kerMap dz (fixedIdx freeIdx hInj k)) = dz) ∧
        (∀ dx, matVecMul (J_full y) dx = vecZero m →
          kerMap (fun k => dx (fixedIdx freeIdx hInj k)) = dx) ∧
        (∀ dz1 dz2, kerMap (vecAdd dz1 dz2) = vecAdd (kerMap dz1) (kerMap dz2)) ∧
        (∀ a dz, kerMap (vecSmul a dz) = vecSmul a (kerMap dz)))) := by
  intro yStar rC F J_y J_full
  have hrC : ∀ c : Fin m, (0 : CReal) ≤ rC c := fun c =>
    (CReal.ofRat_le_iff 0 _).mpr (hr c)
  have hyStarBox : InBox yStar rC yStar := fun c => by
    simp [CReal.sub_self, cAbs_zero, hrC c]
  let κEff : Rat := max 0 κ
  have hκ0 : (0 : CReal) ≤ CReal.ofRat κEff :=
    (CReal.ofRat_le_iff 0 _).mpr (by dsimp only [κEff]; grind)
  have hκ1 : CReal.ofRat κEff < 1 :=
    (CReal.ofRat_lt_iff κEff 1).mpr (by dsimp only [κEff]; grind)
  have hE_norm : ∀ M : MatC m m, (∀ row col, CReal.inIv (M row col) (JIv row col)) →
      matInfNorm (matSub (matId m) (matMul R M)) ≤ CReal.ofRat κEff := by
    intro M hM
    apply matInfNorm_le hκ0
    intro row
    have hrow : finSumC (fun col => cAbs (matSub (matId m) (matMul R M) row col)) ≤
        finSumC (fun col => CReal.ofRat (EIv row col).absMax) :=
      finSumC_le fun col => cAbs_le_of_inIv (hE M hM row col)
    rw [finSumC_ofRat] at hrow
    have hκle : finSumRat (fun col => (EIv row col).absMax) ≤ κEff :=
      Rat.le_trans (hContr row) (by dsimp only [κEff]; grind)
    exact CReal.le_trans hrow ((CReal.ofRat_le_iff _ _).mpr hκle)
  -- Slope matrix identity `F y2 - F y1 = S(y1, y2) * (y2 - y1)`
  let S_mat : VecC m → VecC m → MatC m m := fun y1 y2 row col =>
    slopeDag dag freeIdx (embedActive xStar freeIdx y1)
      (embedActive xStar freeIdx y2) (eqRoots row) col
  have hF_slope : ∀ y1 y2 : VecC m, InBox yStar rC y1 → InBox yStar rC y2 →
      vecSub (F y2) (F y1) = matVecMul (S_mat y1 y2) (vecSub y2 y1) := by
    intro y1 y2 hy1 hy2
    funext row
    have hAg : ∀ k : Fin dag.nVars, (¬ ∃ c : Fin m, freeIdx c = k) →
        embedActive xStar freeIdx y2 k = embedActive xStar freeIdx y1 k := by
      intro k hk; rw [embedActive_fixed _ _ _ hk, embedActive_fixed _ _ _ hk]
    have hsl := dag_slope_identity dag hValid freeIdx hInj hAg
      (hDom y1 hy1) (hDom y2 hy2) (eqRoots row)
    unfold vecSub F matVecMul S_mat
    rw [hsl]
    refine finSumC_congr fun col => ?_
    rw [embedActive_free _ hInj y2 col, embedActive_free _ hInj y1 col]
  -- Krawczyk Newton-like operator `T y = y - R * F y`
  let T : VecC m → VecC m := fun y => vecSub y (matVecMul R (F y))
  have hSubScalar : ∀ a b c d : CReal, (a - c) - (b - d) = (a - b) - (c - d) := by
    intro a b c d; grind
  have hSplitScalar : ∀ ty tys ys e w : CReal, ty - tys = e → tys = ys - w → ty - ys = e - w := by
    intro ty tys ys e w h1 h2; grind
  have hBoxScalar : ∀ e w s lo hi rb : CReal,
      -s ≤ e ∧ e ≤ s → lo ≤ w ∧ w ≤ hi → -lo + s ≤ rb → hi + s ≤ rb →
      -rb ≤ e - w ∧ e - w ≤ rb := by
    intro e w s lo hi rb he hw h1 h2; grind
  have hFixScalar : ∀ a b : CReal, a - b = a → b = 0 := by intro a b h; grind
  have hT_diff : ∀ y1 y2 : VecC m, InBox yStar rC y1 → InBox yStar rC y2 →
      vecSub (T y2) (T y1) =
        matVecMul (matSub (matId m) (matMul R (S_mat y1 y2))) (vecSub y2 y1) := by
    intro y1 y2 hy1 hy2
    rw [matSub_vecMul, matId_vecMul, matMul_vecMul, ← hF_slope y1 y2 hy1 hy2, matVecMul_sub]
    funext row; exact hSubScalar _ _ _ _
  have hT_lip : ∀ y1 y2 : VecC m, InBox yStar rC y1 → InBox yStar rC y2 →
      vecInfNorm (vecSub (T y1) (T y2)) ≤ CReal.ofRat κEff * vecInfNorm (vecSub y1 y2) := by
    intro y1 y2 hy1 hy2
    rw [vecInfNorm_sub_comm (T y1) (T y2), hT_diff y1 y2 hy1 hy2, vecInfNorm_sub_comm y1 y2]
    have h1 := vecInfNorm_matVecMul_le (matSub (matId m) (matMul R (S_mat y1 y2))) (vecSub y2 y1)
    have h2 := hE_norm (S_mat y1 y2) (hJSlope y1 y2 hy1 hy2)
    exact CReal.le_trans h1 (CReal.mul_le_mul_of_nonneg_right h2 (vecInfNorm_nonneg _))
  have hT_self : ∀ y : VecC m, InBox yStar rC y → InBox yStar rC (T y) := by
    intro y hy row
    let E := matSub (matId m) (matMul R (S_mat yStar y))
    have hFY : F yStar = fun i => evalDag dag xStar (eqRoots i) := by
      funext i; dsimp only [F, yStar]; rw [embedActive_self xStar hInj]
    have hsplit : T y row - yStar row =
        matVecMul E (vecSub y yStar) row - matVecMul R (F yStar) row :=
      hSplitScalar _ _ _ _ _ (congrFun (hT_diff yStar y hyStarBox hy) row) rfl
    have hE_row : cAbs (matVecMul E (vecSub y yStar) row) ≤
        CReal.ofRat (finSumRat (fun col => (EIv row col).absMax * r col)) := by
      unfold matVecMul
      have h1 := cAbs_finSumC_le (fun col => E row col * vecSub y yStar col)
      have h2 : finSumC (fun col => cAbs (E row col * vecSub y yStar col)) ≤
          finSumC (fun col => CReal.ofRat ((EIv row col).absMax * r col)) :=
        finSumC_le fun col => by
          rw [cAbs_mul, CReal.ofRat_mul]
          have he := cAbs_le_of_inIv (hE (S_mat yStar y) (hJSlope yStar y hyStarBox hy) row col)
          have hd : cAbs (vecSub y yStar col) ≤ CReal.ofRat (r col) := hy col
          have he0 : (0 : CReal) ≤ CReal.ofRat (EIv row col).absMax :=
            (CReal.ofRat_le_iff 0 _).mpr (KrawIv.absMax_nonneg _)
          exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_right he (cAbs_nonneg _))
            (CReal.mul_le_mul_of_nonneg_left hd he0)
      rw [finSumC_ofRat] at h2
      exact CReal.le_trans h1 h2
    have hw := hW row
    rw [← hFY] at hw
    have hE_bds := cAbs_le_iff.mp hE_row
    have hLo := (CReal.ofRat_le_iff _ _).mpr (hInclLo row)
    have hHi := (CReal.ofRat_le_iff _ _).mpr (hInclHi row)
    rw [CReal.ofRat_add, CReal.ofRat_neg] at hLo
    rw [CReal.ofRat_add] at hHi
    rw [cAbs_le_iff, hsplit]
    exact hBoxScalar _ _ _ _ _ _ hE_bds hw hLo hHi
  -- Invertibility of `J_y(y)` for every `y ∈ [Y]` and invertibility of `R`
  have hJ_inv_all : ∀ y : VecC m, InBox yStar rC y →
      (∃ J_inv : MatC m m, matMul (J_y y) J_inv = matId m ∧ matMul J_inv (J_y y) = matId m) ∧
      (∃ R_inv : MatC m m, matMul R R_inv = matId m ∧ matMul R_inv R = matId m) := by
    intro y hy
    have hJ_eq : J_y y = S_mat y y := by
      funext row col; exact (dag_slope_diag_eq_deriv dag freeIdx _ (eqRoots row) col).symm
    have hJ_in : ∀ row col, CReal.inIv (J_y y row col) (JIv row col) := by
      rw [hJ_eq]; exact hJSlope y y hy hy
    exact neumann_factor_invertible hκ0 hκ1 (hE_norm (J_y y) hJ_in)
  obtain ⟨R_inv, hRR, hRinvR⟩ := (hJ_inv_all yStar hyStarBox).2
  have hFix_iff : ∀ y : VecC m, T y = y ↔ ∀ row : Fin m, F y row = 0 := fun y => by
    constructor
    · intro hTy row
      have hRF : matVecMul R (F y) = vecZero m :=
        funext fun i => hFixScalar _ _ (congrFun hTy i)
      have hm := congrArg (matVecMul R_inv) hRF
      rw [← matMul_vecMul, hRinvR, matId_vecMul, matVecMul_zero] at hm
      exact congrFun hm row
    · intro hFy
      have hFz : F y = vecZero m := funext hFy
      funext row; unfold T vecSub; rw [hFz, matVecMul_zero]; unfold vecZero
      exact CReal.sub_zero (y row)
  -- Banach Contraction on `InBox yStar rC`
  obtain ⟨y_exact, ⟨hyBox, hTyEx⟩, hUniq⟩ :=
    banach_contraction_box hrC T hκ0 hκ1 hT_self hT_lip
  refine ⟨⟨y_exact, ⟨hyBox, (hFix_iff y_exact).mp hTyEx⟩,
      fun y' hy' hFy' => hUniq y' hy' ((hFix_iff y').mpr hFy')⟩,
    fun y hy => (hJ_inv_all y hy).1,
    ⟨R_inv, hRR, hRinvR⟩,
    fun y hy => ?_⟩
  obtain ⟨J_inv, hJR, hJL⟩ := (hJ_inv_all y hy).1
  have hSubEq : (fun row col => J_full y row (freeIdx col)) = J_y y := by
    funext row col
    exact (derivDag_eq_fullDerivDag dag freeIdx _ (eqRoots row) col).symm
  rw [← hSubEq] at hJR hJL
  exact full_row_rank_and_dof (J_full y) freeIdx hInj hJR hJL

/-- **Crown Jewel Theorem (`krawczyk_existence_uniqueness_dof`)**:
Direct flat-DAG interval-checker theorem connecting `DagStrictValIvOk` + `DagSlopeIvOk`
to exact existence, uniqueness, nonsingularity everywhere on `[Y]`, and exact
`DOF = dag.nVars - m` over `Flint.Ref.CReal`. -/
theorem krawczyk_existence_uniqueness_dof (dag : SlvsDag) (hValid : SlvsDagValid dag)
    {m : Nat} (eqRoots : Fin m → Fin dag.nNodes)
    (freeIdx : Fin m → Fin dag.nVars) (hInj : Function.Injective freeIdx)
    (xStar : VecC dag.nVars) (r : Fin m → Rat) (hr : ∀ c : Fin m, (0 : Rat) ≤ r c)
    (xIv : Fin dag.nVars → KrawIv)
    (valIv : Fin dag.nNodes → KrawIv)
    (slopeIv : Fin dag.nNodes → Fin m → KrawIv)
    (hBoxInXIv : ∀ y : VecC m,
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y →
      ∀ k : Fin dag.nVars, CReal.inIv (embedActive xStar freeIdx y k) (xIv k))
    (hValIv : DagStrictValIvOk dag xIv valIv)
    (hSlopeIv : DagSlopeIvOk dag freeIdx valIv slopeIv)
    (R : MatC m m)
    (wIv : Fin m → KrawIv)
    (EIv : Fin m → Fin m → KrawIv)
    (κ : Rat) (hκ_lt : κ < 1)
    (hW : ∀ row : Fin m, CReal.inIv
      (matVecMul R (fun i => evalDag dag xStar (eqRoots i)) row) (wIv row))
    (hE : ∀ M : MatC m m,
      (∀ row col, CReal.inIv (M row col) (slopeIv (eqRoots row) col)) →
      ∀ row col, CReal.inIv (matSub (matId m) (matMul R M) row col) (EIv row col))
    (hContr : ∀ row : Fin m, finSumRat (fun col => (EIv row col).absMax) ≤ κ)
    (hInclHi : ∀ row : Fin m,
      (wIv row).hi + finSumRat (fun col => (EIv row col).absMax * r col) ≤ r row)
    (hInclLo : ∀ row : Fin m,
      -(wIv row).lo + finSumRat (fun col => (EIv row col).absMax * r col) ≤ r row) :
    let yStar : VecC m := fun c => xStar (freeIdx c)
    let rC : VecC m := fun c => CReal.ofRat (r c)
    let F : VecC m → VecC m := fun y row => evalDag dag (embedActive xStar freeIdx y) (eqRoots row)
    let J_y : VecC m → MatC m m := fun y row col =>
      derivDag dag freeIdx (embedActive xStar freeIdx y) (eqRoots row) col
    let J_full : VecC m → MatC m dag.nVars := fun y row k =>
      fullDerivDag dag (embedActive xStar freeIdx y) (eqRoots row) k
    (∃ y_exact : VecC m,
      (InBox yStar rC y_exact ∧ ∀ row : Fin m, F y_exact row = 0) ∧
      ∀ y' : VecC m, InBox yStar rC y' → (∀ row : Fin m, F y' row = 0) → y' = y_exact) ∧
    (∀ y : VecC m, InBox yStar rC y →
      ∃ J_inv : MatC m m, matMul (J_y y) J_inv = matId m ∧ matMul J_inv (J_y y) = matId m) ∧
    (∃ R_inv : MatC m m, matMul R R_inv = matId m ∧ matMul R_inv R = matId m) ∧
    (∀ y : VecC m, InBox yStar rC y →
      (∀ b : VecC m, ∃ dx : VecC dag.nVars, matVecMul (J_full y) dx = b) ∧
      (∃ kerMap : VecC (dag.nVars - m) → VecC dag.nVars,
        (∀ dz, matVecMul (J_full y) (kerMap dz) = vecZero m) ∧
        (∀ dz, (fun k => kerMap dz (fixedIdx freeIdx hInj k)) = dz) ∧
        (∀ dx, matVecMul (J_full y) dx = vecZero m →
          kerMap (fun k => dx (fixedIdx freeIdx hInj k)) = dx) ∧
        (∀ dz1 dz2, kerMap (vecAdd dz1 dz2) = vecAdd (kerMap dz1) (kerMap dz2)) ∧
        (∀ a dz, kerMap (vecSmul a dz) = vecSmul a (kerMap dz)))) :=
  krawczyk_core dag hValid eqRoots freeIdx hInj xStar r hr R wIv
    (fun row col => slopeIv (eqRoots row) col) EIv κ hκ_lt
    (fun y hy => (dag_iv_strict_eval_sound dag hValid xIv valIv hValIv (hBoxInXIv y hy)).1)
    hW
    (fun y1 y2 hy1 hy2 row col =>
      (dag_iv_slope_sound dag hValid freeIdx xIv valIv slopeIv hValIv hSlopeIv
        (hBoxInXIv y1 hy1) (hBoxInXIv y2 hy2) (eqRoots row) col).1)
    hE hContr hInclHi hInclLo

end

/-! ## 4. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 dagDomainOk_of_strict
#assert_std3 dag_slope_diag_eq_deriv
#assert_std3 derivDag_eq_fullDerivDag
#assert_std3 dag_slope_identity
#assert_std3 CReal.inIv_ofRatBall
#assert_std3 CReal.inIv_point
#assert_std3 CReal.inIv_widen
#assert_std3 KrawIv.absMax_nonneg
#assert_std3 cAbs_le_of_inIv
#assert_std3 CReal.inIv_neg
#assert_std3 CReal.inIv_add
#assert_std3 CReal.inIv_sub
#assert_std3 CReal.inIv_mul
#assert_std3 dag_iv_eval_sound
#assert_std3 dag_iv_strict_eval_sound
#assert_std3 dag_iv_slope_sound
#assert_std3 embedActive_free
#assert_std3 embedActive_fixed
#assert_std3 embedActive_self
#assert_std3 krawczyk_core
#assert_std3 krawczyk_existence_uniqueness_dof

end LeanQbe.T.Examples.NumOpt.Slvs.Spec
