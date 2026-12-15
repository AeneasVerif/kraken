/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.NumOpt.Slvs.Ref.Slvs2
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.CRealMat
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.KrawczykMath
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.CertifyBox
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2Wire
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2TrigMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2KrawczykMath`: 13-Op `SLVS2` Krawczyk & `#certifyBox` Theory

Zero-Mathlib (`<= std3`, `0` `sorry`, zero Brouwer topology) formalization of the 13-opcode
transcendental + algebraic `SLVS2` DAG (`CONST..SQUARE`, `SIN`, `COS`, `ASIN`, `ACOS`),
reusing `Spec/CRealMat.lean` and `Proofs/Slvs2TrigMath.lean`:

1. Conservative embedding of 9-op `SlvsDag` (`evalSlvs2Dag_ofSlvsDag`, `derivSlvs2Dag_ofSlvsDag`).
2. Diagonal slope = exact forward-mode derivative (`slvs2Dag_slope_diag_eq_deriv`) and active
   column agreement (`derivSlvs2Dag_eq_fullDerivSlvs2Dag`).
3. Exact 13-op slope identity (`slvs2Dag_slope_identity`).
4. Forward value & interval-slope soundness (`slvs2Dag_iv_eval_sound`,
   `slvs2Dag_iv_strict_eval_sound`, `slvs2Dag_iv_slope_sound`).
5. Krawczyk existence, uniqueness, uniform nonsingularity, & exact `DOF = nVars - m`
   (`slvs2Krawczyk_existence_uniqueness_dof`).
6. High-`m` parametric GD&T `#certifyBox` universal root/guard certification & Lipschitz sheet
   persistence (`slvs2CertifyBox_parametric_krawczyk`, `slvs2CertifyBox_root_lipschitz`,
   `slvs2CertifyBox_root_sheet`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec

private theorem slvs2_cSqrt_pos_of_pos {u : CReal} (hu : (0 : CReal) < u) :
    (0 : CReal) < cSqrt u := by
  refine ⟨cSqrt_nonneg u, fun h0 => ?_⟩
  have hsq := cSqrt_mul_self hu.1
  rw [← h0, CReal.zero_mul] at hsq
  exact hu.2 hsq

private theorem slvs2_cSqrt_sub_id {u u' : CReal} (hu : (0 : CReal) < u) (hu' : (0 : CReal) < u') :
    cSqrt u' - cSqrt u = (u' - u) / (cSqrt u' + cSqrt u) := by
  have hs : (0 : CReal) < cSqrt u' + cSqrt u := by
    have h1 := slvs2_cSqrt_pos_of_pos hu; have h2 := slvs2_cSqrt_pos_of_pos hu'; grind
  have hne : cSqrt u' + cSqrt u ≠ 0 := hs.2.symm
  have hdiff : (cSqrt u' - cSqrt u) * (cSqrt u' + cSqrt u) = u' - u := by
    have h1 := cSqrt_mul_self hu.1; have h2 := cSqrt_mul_self hu'.1
    calc
      (cSqrt u' - cSqrt u) * (cSqrt u' + cSqrt u) =
          cSqrt u' * cSqrt u' - cSqrt u * cSqrt u := by grind
      _ = u' - u := by rw [h2, h1]
  have hmul := congrArg (· * (cSqrt u' + cSqrt u)⁻¹) hdiff
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one, ← CReal.div_eq_mul_inv] at hmul
  exact hmul

private theorem slvs2_div_sub_id {u u' v v' : CReal} (hv : v ≠ 0) (hv' : v' ≠ 0) :
    u' / v' - u / v = (v * (u' - u) - u * (v' - v)) / (v * v') := by
  have hvv' : v * v' ≠ 0 := fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hv hv'
  have hmul : (u' / v' - u / v) * (v * v') = v * (u' - u) - u * (v' - v) := by
    rw [CReal.sub_mul, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
    have h1 : u' * v'⁻¹ * (v * v') = u' * v := by
      calc u' * v'⁻¹ * (v * v') = u' * v * (v'⁻¹ * v') := by grind
      _ = u' * v := by rw [CReal.inv_mul_cancel hv', CReal.mul_one]
    have h2 : u * v⁻¹ * (v * v') = u * v' := by
      calc u * v⁻¹ * (v * v') = u * v' * (v⁻¹ * v) := by grind
      _ = u * v' := by rw [CReal.inv_mul_cancel hv, CReal.mul_one]
    rw [h1, h2]; grind
  have h := congrArg (· * (v * v')⁻¹) hmul
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hvv', CReal.mul_one, ← CReal.div_eq_mul_inv] at h
  exact h

private theorem slvs2_creal_pos_of_pos_le {a b : CReal} (ha : (0 : CReal) < a) (hab : a ≤ b) :
    (0 : CReal) < b := by
  grind

private theorem slvs2_lipschitz_rearrange {d κ rNorm Lp dp : CReal}
    (hκ1 : κ < 1) (hd : d ≤ κ * d + rNorm * (Lp * dp)) :
    d ≤ rNorm * Lp / (1 - κ) * dp := by
  have h1κ : (0 : CReal) < 1 - κ := by grind
  have hle : (1 - κ) * d ≤ rNorm * Lp * dp := by grind
  have hinv := ((Lean.Grind.Field.IsOrdered.inv_pos_iff (a := 1 - κ)).mpr h1κ).1
  have hm := CReal.mul_le_mul_of_nonneg_left hle hinv
  rw [← CReal.mul_assoc, CReal.inv_mul_cancel h1κ.2.symm, CReal.one_mul] at hm
  rw [CReal.div_eq_mul_inv]
  have hrhs : (1 - κ)⁻¹ * (rNorm * Lp * dp) = rNorm * Lp * (1 - κ)⁻¹ * dp := by grind
  rwa [hrhs] at hm

private theorem slvs2_vec_sub_decomp {a b c : CReal} : a - b = (a - b - c) + c := by grind

public section

/-! ## 1. Conservative Embedding, Diagonal Slope, & Active Column Agreement -/

/-- Conservative embedding: `Slvs2Dag.ofSlvsDag` preserves exact `KrawczykMath.evalDag`. -/
theorem evalSlvs2Dag_ofSlvsDag (dag : SlvsDag) (x : VecC dag.nVars) (i : Fin dag.nNodes) :
    evalSlvs2Dag (Slvs2Dag.ofSlvsDag dag) x i = evalDag dag x i := by
  let tdag := Slvs2Dag.ofSlvsDag dag
  let x' : VecC tdag.nVars := x
  have aux : ∀ k : Nat, evalSlvs2DagNat tdag x' k = evalDagNat dag x k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rw [evalSlvs2DagNat, evalDagNat]
      by_cases hk : k < dag.nNodes
      · have hk' : k < tdag.nNodes := hk
        simp only [hk', hk, ↓reduceDIte]
        have hsub : ∀ idx : Nat,
            (if _ : idx < k then evalSlvs2DagNat tdag x' idx else 0) =
            (if _ : idx < k then evalDagNat dag x idx else 0) := fun idx => by
          by_cases h : idx < k
          · simp only [h, ↓reduceDIte]; exact ih idx h
          · simp only [h, ↓reduceDIte]
        have hnd : tdag.nodes ⟨k, hk'⟩ =
            { op := Slvs2Op.ofSlvsOp (dag.nodes ⟨k, hk⟩).op,
              a := (dag.nodes ⟨k, hk⟩).a, b := (dag.nodes ⟨k, hk⟩).b } := rfl
        rw [hnd]
        cases (dag.nodes ⟨k, hk⟩).op <;> simp only [Slvs2Op.ofSlvsOp, hsub] <;> rfl
      · have hk' : ¬ k < tdag.nNodes := hk
        simp only [hk', hk, ↓reduceDIte]
  exact aux i.val

/-- Conservative embedding: `Slvs2Dag.ofSlvsDag` preserves exact `KrawczykMath.derivDag`. -/
theorem derivSlvs2Dag_ofSlvsDag (dag : SlvsDag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (x : VecC dag.nVars) (i : Fin dag.nNodes) (c : Fin m) :
    derivSlvs2Dag (Slvs2Dag.ofSlvsDag dag) selIdx x i c = derivDag dag selIdx x i c := by
  let tdag := Slvs2Dag.ofSlvsDag dag
  let x' : VecC tdag.nVars := x
  let selIdx' : Fin m → Fin tdag.nVars := selIdx
  have hEval : ∀ k : Nat, k < dag.nNodes → evalSlvs2DagNat tdag x' k = evalDagNat dag x k :=
    fun k hk => evalSlvs2Dag_ofSlvsDag dag x ⟨k, hk⟩
  have aux : ∀ k : Nat, derivSlvs2DagNat tdag selIdx' x' k c = derivDagNat dag selIdx x k c := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rw [derivSlvs2DagNat, derivDagNat]
      by_cases hk : k < dag.nNodes
      · have hk' : k < tdag.nNodes := hk
        simp only [hk', hk, ↓reduceDIte]
        have hsubE : ∀ idx : Nat,
            (if _ : idx < k then evalSlvs2DagNat tdag x' idx else 0) =
            (if _ : idx < k then evalDagNat dag x idx else 0) := fun idx => by
          by_cases h : idx < k
          · simp only [h, ↓reduceDIte]; exact hEval idx (Nat.lt_trans h hk)
          · simp only [h, ↓reduceDIte]
        have hsubD : ∀ idx : Nat,
            (if _ : idx < k then derivSlvs2DagNat tdag selIdx' x' idx c else 0) =
            (if _ : idx < k then derivDagNat dag selIdx x idx c else 0) := fun idx => by
          by_cases h : idx < k
          · simp only [h, ↓reduceDIte]; exact ih idx h
          · simp only [h, ↓reduceDIte]
        have hnd : tdag.nodes ⟨k, hk'⟩ =
            { op := Slvs2Op.ofSlvsOp (dag.nodes ⟨k, hk⟩).op,
              a := (dag.nodes ⟨k, hk⟩).a, b := (dag.nodes ⟨k, hk⟩).b } := rfl
        rw [hnd]
        cases (dag.nodes ⟨k, hk⟩).op <;> simp only [Slvs2Op.ofSlvsOp, hsubE, hsubD] <;> rfl
      · have hk' : ¬ k < tdag.nNodes := hk
        simp only [hk', hk, ↓reduceDIte]
  exact aux i.val

/-- Diagonal slope equals exact forward-mode derivative on 13-op `Slvs2Dag`. -/
theorem slvs2Dag_slope_diag_eq_deriv (dag : Slvs2Dag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (x : VecC dag.nVars) (i : Fin dag.nNodes) (c : Fin m) :
    slopeSlvs2Dag dag selIdx x x i c = derivSlvs2Dag dag selIdx x i c := by
  have aux : ∀ k : Nat,
      slopeSlvs2DagNat dag selIdx x x k c = derivSlvs2DagNat dag selIdx x k c := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rw [slopeSlvs2DagNat, derivSlvs2DagNat]
      by_cases hk : k < dag.nNodes
      · simp only [hk, ↓reduceDIte]
        have hsub : ∀ idx : Nat,
            (if _ : idx < k then slopeSlvs2DagNat dag selIdx x x idx c else 0) =
            (if _ : idx < k then derivSlvs2DagNat dag selIdx x idx c else 0) := fun idx => by
          by_cases h : idx < k
          · simp only [h, ↓reduceDIte]; exact ih idx h
          · simp only [h, ↓reduceDIte]
        cases (dag.nodes ⟨k, hk⟩).op <;>
          simp [hsub, slopeSin_diag, slopeCos_diag, slopeAsin_diag, slopeAcos_diag]
      · simp only [hk, ↓reduceDIte]
  exact aux i.val

/-- Active partial derivative equals the selected column of the full Jacobian on `Slvs2Dag`. -/
theorem derivSlvs2Dag_eq_fullDerivSlvs2Dag (dag : Slvs2Dag) {m : Nat}
    (selIdx : Fin m → Fin dag.nVars) (x : VecC dag.nVars) (i : Fin dag.nNodes) (c : Fin m) :
    derivSlvs2Dag dag selIdx x i c = fullDerivSlvs2Dag dag x i (selIdx c) := by
  have aux : ∀ k : Nat,
      derivSlvs2DagNat dag selIdx x k c = derivSlvs2DagNat dag id x k (selIdx c) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rw [derivSlvs2DagNat, derivSlvs2DagNat]
      by_cases hk : k < dag.nNodes
      · simp only [hk, ↓reduceDIte]
        have hsub : ∀ idx : Nat,
            (if _ : idx < k then derivSlvs2DagNat dag selIdx x idx c else 0) =
            (if _ : idx < k then derivSlvs2DagNat dag id x idx (selIdx c) else 0) := fun idx => by
          by_cases h : idx < k
          · simp only [h, ↓reduceDIte]; exact ih idx h
          · simp only [h, ↓reduceDIte]
        cases (dag.nodes ⟨k, hk⟩).op <;> simp [hsub]
      · simp only [hk, ↓reduceDIte]
  exact aux i.val

/-! ## 2. Exact 13-Op Slope Identity & Interval Evaluation / Slope Soundness -/

/-- **Exact 13-Op Algebraic + Trig Slope Identity** (`CONST..SQUARE`, `SIN..ACOS`). -/
theorem slvs2Dag_slope_identity (dag : Slvs2Dag) (hValid : Slvs2DagValid dag)
    {m : Nat} (selIdx : Fin m → Fin dag.nVars) (hInj : Function.Injective selIdx)
    {x y : VecC dag.nVars}
    (hAgree : ∀ k : Fin dag.nVars, (¬ ∃ c : Fin m, selIdx c = k) → y k = x k)
    (hDomX : Slvs2DagStrictDomainOk dag x) (hDomY : Slvs2DagStrictDomainOk dag y)
    (i : Fin dag.nNodes) :
    evalSlvs2Dag dag y i - evalSlvs2Dag dag x i =
      finSumC (fun c : Fin m =>
        slopeSlvs2Dag dag selIdx x y i c * (y (selIdx c) - x (selIdx c))) := by
  have hMulLin : ∀ a b c d e : CReal, (a * b + c * d) * e = a * (b * e) + c * (d * e) := by
    intro a b c d e; grind
  have hDivLin : ∀ u v v' su sv d : CReal,
      (v * su - u * sv) / (v * v') * d = (v * v')⁻¹ * (v * (su * d) - u * (sv * d)) := by
    intro u v v' su sv d; rw [CReal.div_eq_mul_inv]; grind
  have hSqrtLin : ∀ s su d : CReal, su / s * d = s⁻¹ * (su * d) := by
    intro s su d; rw [CReal.div_eq_mul_inv]; grind
  have hScaleLin : ∀ k su d : CReal, k * su * d = k * (su * d) := by
    intro k su d; grind
  have aux : ∀ (k : Nat) (hk : k < dag.nNodes),
      evalSlvs2DagNat dag y k - evalSlvs2DagNat dag x k =
        finSumC (fun c : Fin m =>
          slopeSlvs2DagNat dag selIdx x y k c * (y (selIdx c) - x (selIdx c))) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hv := hValid ⟨k, hk⟩
      have hdx := hDomX ⟨k, hk⟩
      have hdy := hDomY ⟨k, hk⟩
      conv => lhs; arg 1; rw [evalSlvs2DagNat]
      conv => lhs; arg 2; rw [evalSlvs2DagNat]
      simp only [hk, ↓reduceDIte]
      have hslope : ∀ c : Fin m, slopeSlvs2DagNat dag selIdx x y k c =
          let nd := dag.nodes ⟨k, hk⟩
          match nd.op with
          | .const  => 0
          | .param  => if ha : nd.a < dag.nVars then (if selIdx c = ⟨nd.a, ha⟩ then 1 else 0) else 0
          | .add    => (if _ : nd.a < k then slopeSlvs2DagNat dag selIdx x y nd.a c else 0) +
                       (if _ : nd.b < k then slopeSlvs2DagNat dag selIdx x y nd.b c else 0)
          | .sub    => (if _ : nd.a < k then slopeSlvs2DagNat dag selIdx x y nd.a c else 0) -
                       (if _ : nd.b < k then slopeSlvs2DagNat dag selIdx x y nd.b c else 0)
          | .mul    =>
            let u := if _ : nd.a < k then evalSlvs2DagNat dag x nd.a else 0
            let v' := if _ : nd.b < k then evalSlvs2DagNat dag y nd.b else 0
            let su := if _ : nd.a < k then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
            let sv := if _ : nd.b < k then slopeSlvs2DagNat dag selIdx x y nd.b c else 0
            v' * su + u * sv
          | .div    =>
            let u := if _ : nd.a < k then evalSlvs2DagNat dag x nd.a else 0
            let v := if _ : nd.b < k then evalSlvs2DagNat dag x nd.b else 0
            let v' := if _ : nd.b < k then evalSlvs2DagNat dag y nd.b else 0
            let su := if _ : nd.a < k then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
            let sv := if _ : nd.b < k then slopeSlvs2DagNat dag selIdx x y nd.b c else 0
            (v * su - u * sv) / (v * v')
          | .neg    => -(if _ : nd.a < k then slopeSlvs2DagNat dag selIdx x y nd.a c else 0)
          | .sqrt   =>
            let u := if _ : nd.a < k then evalSlvs2DagNat dag x nd.a else 0
            let u' := if _ : nd.a < k then evalSlvs2DagNat dag y nd.a else 0
            let su := if _ : nd.a < k then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
            su / (cSqrt u' + cSqrt u)
          | .square =>
            let u := if _ : nd.a < k then evalSlvs2DagNat dag x nd.a else 0
            let u' := if _ : nd.a < k then evalSlvs2DagNat dag y nd.a else 0
            let su := if _ : nd.a < k then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
            (u' + u) * su
          | .sin    =>
            let u := if _ : nd.a < k then evalSlvs2DagNat dag x nd.a else 0
            let u' := if _ : nd.a < k then evalSlvs2DagNat dag y nd.a else 0
            let su := if _ : nd.a < k then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
            slopeSin u u' * su
          | .cos    =>
            let u := if _ : nd.a < k then evalSlvs2DagNat dag x nd.a else 0
            let u' := if _ : nd.a < k then evalSlvs2DagNat dag y nd.a else 0
            let su := if _ : nd.a < k then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
            slopeCos u u' * su
          | .asin   =>
            let u := if _ : nd.a < k then evalSlvs2DagNat dag x nd.a else 0
            let u' := if _ : nd.a < k then evalSlvs2DagNat dag y nd.a else 0
            let su := if _ : nd.a < k then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
            slopeAsin u u' * su
          | .acos   =>
            let u := if _ : nd.a < k then evalSlvs2DagNat dag x nd.a else 0
            let u' := if _ : nd.a < k then evalSlvs2DagNat dag y nd.a else 0
            let su := if _ : nd.a < k then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
            slopeAcos u u' * su := fun c => by
          rw [slopeSlvs2DagNat]; simp only [hk, ↓reduceDIte]; rfl
      rw [finSumC_congr fun c => by rw [hslope c]]
      cases hop : (dag.nodes ⟨k, hk⟩).op <;> simp only [hop] at hv hdx hdy ⊢
      · rw [finSumC_congr fun c => CReal.zero_mul _, finSumC_zero, CReal.sub_self]
      · have ha : (dag.nodes ⟨k, hk⟩).a < dag.nVars := hv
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
      · obtain ⟨ha, hb⟩ := hv; simp only [ha, hb, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk); have ihb := ih _ hb (Nat.lt_trans hb hk)
        rw [finSumC_congr (fun c => CReal.add_mul ..), finSumC_add, ← iha, ← ihb]
        clear ih hValid hAgree hDomX hDomY hslope; grind
      · obtain ⟨ha, hb⟩ := hv; simp only [ha, hb, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk); have ihb := ih _ hb (Nat.lt_trans hb hk)
        rw [finSumC_congr (fun c => CReal.sub_mul ..), finSumC_sub, ← iha, ← ihb]
        clear ih hValid hAgree hDomX hDomY hslope; grind
      · obtain ⟨ha, hb⟩ := hv; simp only [ha, hb, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk); have ihb := ih _ hb (Nat.lt_trans hb hk)
        rw [finSumC_congr (fun c => hMulLin _ _ _ _ _),
          finSumC_add, finSumC_mul_left, finSumC_mul_left, ← iha, ← ihb]
        clear ih hValid hAgree hDomX hDomY hslope; grind
      · obtain ⟨ha, hb⟩ := hv; simp only [ha, hb, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk); have ihb := ih _ hb (Nat.lt_trans hb hk)
        have hbn : (dag.nodes ⟨k, hk⟩).b < dag.nNodes := Nat.lt_trans hb hk
        have hvx : evalSlvs2DagNat dag x (dag.nodes ⟨k, hk⟩).b ≠ 0 := hdx hbn
        have hvy : evalSlvs2DagNat dag y (dag.nodes ⟨k, hk⟩).b ≠ 0 := hdy hbn
        rw [slvs2_div_sub_id hvx hvy, finSumC_congr (fun c => hDivLin _ _ _ _ _ _),
          finSumC_mul_left, finSumC_sub, finSumC_mul_left, finSumC_mul_left, ← iha, ← ihb,
          CReal.div_eq_mul_inv, CReal.mul_comm]
      · have ha : (dag.nodes ⟨k, hk⟩).a < k := hv; simp only [ha, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        rw [finSumC_congr (fun c => CReal.neg_mul ..), finSumC_neg, ← iha]
        clear ih hValid hAgree hDomX hDomY hslope; grind
      · have ha : (dag.nodes ⟨k, hk⟩).a < k := hv; simp only [ha, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        have han : (dag.nodes ⟨k, hk⟩).a < dag.nNodes := Nat.lt_trans ha hk
        have hux : (0 : CReal) < evalSlvs2DagNat dag x (dag.nodes ⟨k, hk⟩).a := hdx han
        have huy : (0 : CReal) < evalSlvs2DagNat dag y (dag.nodes ⟨k, hk⟩).a := hdy han
        rw [slvs2_cSqrt_sub_id hux huy, finSumC_congr (fun c => hSqrtLin _ _ _),
          finSumC_mul_left, ← iha, CReal.div_eq_mul_inv, CReal.mul_comm]
      · have ha : (dag.nodes ⟨k, hk⟩).a < k := hv; simp only [ha, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        rw [finSumC_congr (fun c => hScaleLin _ _ _), finSumC_mul_left, ← iha]
        clear ih hValid hAgree hDomX hDomY hslope; grind
      · have ha : (dag.nodes ⟨k, hk⟩).a < k := hv; simp only [ha, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        rw [slopeSin_identity, finSumC_congr (fun c => hScaleLin _ _ _), finSumC_mul_left, ← iha]
      · have ha : (dag.nodes ⟨k, hk⟩).a < k := hv; simp only [ha, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        rw [slopeCos_identity, finSumC_congr (fun c => hScaleLin _ _ _), finSumC_mul_left, ← iha]
      · have ha : (dag.nodes ⟨k, hk⟩).a < k := hv; simp only [ha, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        rw [slopeAsin_identity, finSumC_congr (fun c => hScaleLin _ _ _), finSumC_mul_left, ← iha]
      · have ha : (dag.nodes ⟨k, hk⟩).a < k := hv; simp only [ha, ↓reduceDIte]
        have iha := ih _ ha (Nat.lt_trans ha hk)
        rw [slopeAcos_identity, finSumC_congr (fun c => hScaleLin _ _ _), finSumC_mul_left, ← iha]
  exact aux i.val i.isLt

/-- Non-strict forward interval soundness on 13-op `Slvs2Dag` (for residual mode). -/
theorem slvs2Dag_iv_eval_sound (dag : Slvs2Dag) (hValid : Slvs2DagValid dag)
    (xIv : Fin dag.nVars → KrawIv) (valIv : Fin dag.nNodes → KrawIv)
    (hIv : Slvs2DagValIvOk dag xIv valIv) {x : VecC dag.nVars}
    (hx : ∀ k : Fin dag.nVars, CReal.inIv (x k) (xIv k)) :
    Slvs2DagDomainOk dag x ∧ ∀ i : Fin dag.nNodes, CReal.inIv (evalSlvs2Dag dag x i) (valIv i) := by
  have hEval : ∀ (k : Nat) (hk : k < dag.nNodes),
      CReal.inIv (evalSlvs2DagNat dag x k) (valIv ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hv := hValid ⟨k, hk⟩; have hi := hIv ⟨k, hk⟩
      rw [evalSlvs2DagNat]; simp only [hk, ↓reduceDIte]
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
      · simp only [hv, ↓reduceDIte]; exact hi (Nat.lt_trans hv hk) _ (ih _ hv (Nat.lt_trans hv hk))
      · simp only [hv, ↓reduceDIte]
        exact (hi (Nat.lt_trans hv hk)).2 _ (ih _ hv (Nat.lt_trans hv hk))
      · simp only [hv, ↓reduceDIte]; exact hi (Nat.lt_trans hv hk) _ (ih _ hv (Nat.lt_trans hv hk))
      · simp only [hv, ↓reduceDIte]; exact hi (Nat.lt_trans hv hk) _ (ih _ hv (Nat.lt_trans hv hk))
      · simp only [hv, ↓reduceDIte]; exact hi (Nat.lt_trans hv hk) _ (ih _ hv (Nat.lt_trans hv hk))
      · simp only [hv, ↓reduceDIte]
        exact (hi (Nat.lt_trans hv hk)).2 _ (ih _ hv (Nat.lt_trans hv hk))
      · simp only [hv, ↓reduceDIte]
        exact (hi (Nat.lt_trans hv hk)).2 _ (ih _ hv (Nat.lt_trans hv hk))
  refine ⟨fun i => ?_, fun i => hEval i.val i.isLt⟩
  have hv := hValid i; have hi := hIv i
  cases hop : (dag.nodes i).op <;> simp only [hop] at hv hi ⊢
  · intro hb
    have hnz := (hi (Nat.lt_trans hv.1 i.isLt) hb).1
    have hmem := hEval _ hb
    rcases hnz with hpos | hneg
    · have h0 : (0 : CReal) < CReal.ofRat (valIv ⟨(dag.nodes i).b, hb⟩).lo :=
        (CReal.ofRat_lt_iff 0 _).mpr hpos
      have h1 := hmem.1; change evalSlvs2DagNat dag x (dag.nodes i).b ≠ 0
      clear hValid hIv hx hEval hv hi; grind
    · have h0 : CReal.ofRat (valIv ⟨(dag.nodes i).b, hb⟩).hi < (0 : CReal) :=
        (CReal.ofRat_lt_iff _ 0).mpr hneg
      have h2 := hmem.2; change evalSlvs2DagNat dag x (dag.nodes i).b ≠ 0
      clear hValid hIv hx hEval hv hi; grind
  · intro ha
    have hnn : (0 : CReal) ≤ CReal.ofRat (valIv ⟨(dag.nodes i).a, ha⟩).lo :=
      (CReal.ofRat_le_iff 0 _).mpr (hi ha).1
    exact CReal.le_trans hnn (hEval _ ha).1
  · intro ha
    have hlo : -(1 : CReal) < CReal.ofRat (valIv ⟨(dag.nodes i).a, ha⟩).lo := by
      have := (CReal.ofRat_lt_iff (-1) _).mpr (hi ha).1.1
      rwa [CReal.ofRat_neg, CReal.ofRat_one] at this
    have hhi : CReal.ofRat (valIv ⟨(dag.nodes i).a, ha⟩).hi < 1 := by
      have := (CReal.ofRat_lt_iff _ 1).mpr (hi ha).1.2
      rwa [CReal.ofRat_one] at this
    have hm1 := (hEval _ ha).1; have hm2 := (hEval _ ha).2
    change -(1 : CReal) < evalSlvs2DagNat dag x (dag.nodes i).a ∧
      evalSlvs2DagNat dag x (dag.nodes i).a < 1
    exact ⟨by clear hValid hIv hx hEval hv hi; grind, by clear hValid hIv hx hEval hv hi; grind⟩
  · intro ha
    have hlo : -(1 : CReal) < CReal.ofRat (valIv ⟨(dag.nodes i).a, ha⟩).lo := by
      have := (CReal.ofRat_lt_iff (-1) _).mpr (hi ha).1.1
      rwa [CReal.ofRat_neg, CReal.ofRat_one] at this
    have hhi : CReal.ofRat (valIv ⟨(dag.nodes i).a, ha⟩).hi < 1 := by
      have := (CReal.ofRat_lt_iff _ 1).mpr (hi ha).1.2
      rwa [CReal.ofRat_one] at this
    have hm1 := (hEval _ ha).1; have hm2 := (hEval _ ha).2
    change -(1 : CReal) < evalSlvs2DagNat dag x (dag.nodes i).a ∧
      evalSlvs2DagNat dag x (dag.nodes i).a < 1
    exact ⟨by clear hValid hIv hx hEval hv hi; grind, by clear hValid hIv hx hEval hv hi; grind⟩

/-- Strict forward interval soundness on 13-op `Slvs2Dag` (`div≠0`, `sqrt>0`, `|asin/acos|<1`). -/
theorem slvs2Dag_iv_strict_eval_sound (dag : Slvs2Dag) (hValid : Slvs2DagValid dag)
    (xIv : Fin dag.nVars → KrawIv) (valIv : Fin dag.nNodes → KrawIv)
    (hIv : Slvs2DagStrictValIvOk dag xIv valIv) {x : VecC dag.nVars}
    (hx : ∀ k : Fin dag.nVars, CReal.inIv (x k) (xIv k)) :
    Slvs2DagStrictDomainOk dag x ∧
      ∀ i : Fin dag.nNodes, CReal.inIv (evalSlvs2Dag dag x i) (valIv i) := by
  have hNonStrict : Slvs2DagValIvOk dag xIv valIv := by
    intro i; have hi := hIv i
    cases hop : (dag.nodes i).op <;> simp only [hop] at hi ⊢
    · exact hi
    · exact hi
    · exact hi
    · exact hi
    · exact hi
    · exact hi
    · exact hi
    · intro ha; exact ⟨Rat.le_of_lt (hi ha).1, (hi ha).2⟩
    · exact hi
    · exact hi
    · exact hi
    · exact hi
    · exact hi
  obtain ⟨hDom, hEval⟩ := slvs2Dag_iv_eval_sound dag hValid xIv valIv hNonStrict hx
  refine ⟨fun i => ?_, hEval⟩
  have hdi := hDom i; have hi := hIv i
  cases hop : (dag.nodes i).op <;> simp only [hop] at hdi hi ⊢
  · exact hdi
  · intro ha
    have hpos : (0 : CReal) < CReal.ofRat (valIv ⟨(dag.nodes i).a, ha⟩).lo :=
      (CReal.ofRat_lt_iff 0 _).mpr (hi ha).1
    exact slvs2_creal_pos_of_pos_le hpos (hEval ⟨(dag.nodes i).a, ha⟩).1
  · exact hdi
  · exact hdi

/-- Forward-mode interval-slope soundness on 13-op `Slvs2Dag`: encloses both exact 2-point
slopes `slopeSlvs2Dag` and exact derivatives `derivSlvs2Dag` for all `x, y ∈ [X]`. -/
theorem slvs2Dag_iv_slope_sound (dag : Slvs2Dag) (hValid : Slvs2DagValid dag)
    {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (xIv : Fin dag.nVars → KrawIv) (valIv : Fin dag.nNodes → KrawIv)
    (slopeIv : Fin dag.nNodes → Fin m → KrawIv)
    (hValIv : Slvs2DagStrictValIvOk dag xIv valIv)
    (hSlopeIv : Slvs2DagSlopeIvOk dag selIdx valIv slopeIv)
    {x y : VecC dag.nVars}
    (hx : ∀ k : Fin dag.nVars, CReal.inIv (x k) (xIv k))
    (hy : ∀ k : Fin dag.nVars, CReal.inIv (y k) (xIv k)) :
    ∀ (i : Fin dag.nNodes) (c : Fin m),
      CReal.inIv (slopeSlvs2Dag dag selIdx x y i c) (slopeIv i c) ∧
      CReal.inIv (derivSlvs2Dag dag selIdx y i c) (slopeIv i c) := by
  have hPair : ∀ (a b : VecC dag.nVars),
      (∀ k, CReal.inIv (a k) (xIv k)) → (∀ k, CReal.inIv (b k) (xIv k)) →
      ∀ (i : Fin dag.nNodes) (c : Fin m),
        CReal.inIv (slopeSlvs2Dag dag selIdx a b i c) (slopeIv i c) := by
    intro a b haIv hbIv i c
    have hVa := (slvs2Dag_iv_strict_eval_sound dag hValid xIv valIv hValIv haIv).2
    have hVb := (slvs2Dag_iv_strict_eval_sound dag hValid xIv valIv hValIv hbIv).2
    have aux : ∀ (k : Nat) (hk : k < dag.nNodes),
        CReal.inIv (slopeSlvs2DagNat dag selIdx a b k c) (slopeIv ⟨k, hk⟩ c) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        have hv := hValid ⟨k, hk⟩; have hs := hSlopeIv ⟨k, hk⟩ c
        rw [slopeSlvs2DagNat]; simp only [hk, ↓reduceDIte]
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
        · simp only [hv, ↓reduceDIte]
          exact hs (Nat.lt_trans hv hk) _ _ _
            (hVa ⟨_, Nat.lt_trans hv hk⟩) (hVb ⟨_, Nat.lt_trans hv hk⟩)
            (ih _ hv (Nat.lt_trans hv hk))
        · simp only [hv, ↓reduceDIte]
          exact hs (Nat.lt_trans hv hk) _ _ _
            (hVa ⟨_, Nat.lt_trans hv hk⟩) (hVb ⟨_, Nat.lt_trans hv hk⟩)
            (ih _ hv (Nat.lt_trans hv hk))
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
  rw [← slvs2Dag_slope_diag_eq_deriv]
  exact hPair y y hy hy i c

/-! ## 3. Krawczyk Existence, Uniqueness, Regularity, Exact DOF, & `#certifyBox` -/

/-- **13-Op `SLVS2` Krawczyk Existence, Uniqueness, Nonsingularity, & Exact `DOF = nVars - m`**. -/
theorem slvs2Krawczyk_existence_uniqueness_dof (dag : Slvs2Dag) (hValid : Slvs2DagValid dag)
    {m : Nat} (eqRoots : Fin m → Fin dag.nNodes)
    (freeIdx : Fin m → Fin dag.nVars) (hInj : Function.Injective freeIdx)
    (xStar : VecC dag.nVars) (r : Fin m → Rat) (hr : ∀ c : Fin m, (0 : Rat) ≤ r c)
    (xIv : Fin dag.nVars → KrawIv)
    (valIv : Fin dag.nNodes → KrawIv)
    (slopeIv : Fin dag.nNodes → Fin m → KrawIv)
    (hBoxInXIv : ∀ y : VecC m,
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y →
      ∀ k : Fin dag.nVars, CReal.inIv (embedActive xStar freeIdx y k) (xIv k))
    (hValIv : Slvs2DagStrictValIvOk dag xIv valIv)
    (hSlopeIv : Slvs2DagSlopeIvOk dag freeIdx valIv slopeIv)
    (R : MatC m m)
    (wIv : Fin m → KrawIv)
    (EIv : Fin m → Fin m → KrawIv)
    (κ : Rat) (hκ_lt : κ < 1)
    (hW : ∀ row : Fin m, CReal.inIv
      (matVecMul R (fun i => evalSlvs2Dag dag xStar (eqRoots i)) row) (wIv row))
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
    let F : VecC m → VecC m := fun y row =>
      evalSlvs2Dag dag (embedActive xStar freeIdx y) (eqRoots row)
    let J_y : VecC m → MatC m m := fun y row col =>
      derivSlvs2Dag dag freeIdx (embedActive xStar freeIdx y) (eqRoots row) col
    let J_full : VecC m → MatC m dag.nVars := fun y row k =>
      fullDerivSlvs2Dag dag (embedActive xStar freeIdx y) (eqRoots row) k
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
        (∀ a dz, kerMap (vecSmul a dz) = vecSmul a (kerMap dz)))) := by
  intro yStar rC F J_y J_full
  have hrC : ∀ c : Fin m, (0 : CReal) ≤ rC c := fun c => (CReal.ofRat_le_iff 0 _).mpr (hr c)
  have hyStarBox : InBox yStar rC yStar := fun c => by simp [CReal.sub_self, cAbs_zero, hrC c]
  let κEff : Rat := max 0 κ
  have hκ0 : (0 : CReal) ≤ CReal.ofRat κEff :=
    (CReal.ofRat_le_iff 0 _).mpr (by dsimp only [κEff]; grind)
  have hκ1 : CReal.ofRat κEff < 1 :=
    (CReal.ofRat_lt_iff κEff 1).mpr (by dsimp only [κEff]; grind)
  have hE_norm : ∀ M : MatC m m,
      (∀ row col, CReal.inIv (M row col) (slopeIv (eqRoots row) col)) →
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
  have hDom : ∀ y : VecC m, InBox yStar rC y →
      Slvs2DagStrictDomainOk dag (embedActive xStar freeIdx y) :=
    fun y hy => (slvs2Dag_iv_strict_eval_sound dag hValid xIv valIv hValIv (hBoxInXIv y hy)).1
  have hJSlope : ∀ y1 y2 : VecC m, InBox yStar rC y1 → InBox yStar rC y2 →
      ∀ row col : Fin m,
        CReal.inIv
          (slopeSlvs2Dag dag freeIdx (embedActive xStar freeIdx y1)
            (embedActive xStar freeIdx y2) (eqRoots row) col)
          (slopeIv (eqRoots row) col) :=
    fun y1 y2 hy1 hy2 row col =>
      (slvs2Dag_iv_slope_sound dag hValid freeIdx xIv valIv slopeIv hValIv hSlopeIv
        (hBoxInXIv y1 hy1) (hBoxInXIv y2 hy2) (eqRoots row) col).1
  let S_mat : VecC m → VecC m → MatC m m := fun y1 y2 row col =>
    slopeSlvs2Dag dag freeIdx (embedActive xStar freeIdx y1)
      (embedActive xStar freeIdx y2) (eqRoots row) col
  have hF_slope : ∀ y1 y2 : VecC m, InBox yStar rC y1 → InBox yStar rC y2 →
      vecSub (F y2) (F y1) = matVecMul (S_mat y1 y2) (vecSub y2 y1) := by
    intro y1 y2 hy1 hy2
    funext row
    have hAg : ∀ k : Fin dag.nVars, (¬ ∃ c : Fin m, freeIdx c = k) →
        embedActive xStar freeIdx y2 k = embedActive xStar freeIdx y1 k := by
      intro k hk; rw [embedActive_fixed _ _ _ hk, embedActive_fixed _ _ _ hk]
    have hsl := slvs2Dag_slope_identity dag hValid freeIdx hInj hAg
      (hDom y1 hy1) (hDom y2 hy2) (eqRoots row)
    unfold vecSub F matVecMul S_mat
    rw [hsl]
    refine finSumC_congr fun col => ?_
    rw [embedActive_free _ hInj y2 col, embedActive_free _ hInj y1 col]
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
    have hFY : F yStar = fun i => evalSlvs2Dag dag xStar (eqRoots i) := by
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
    have hw := hW row; rw [← hFY] at hw
    have hE_bds := cAbs_le_iff.mp hE_row
    have hLo := (CReal.ofRat_le_iff _ _).mpr (hInclLo row)
    have hHi := (CReal.ofRat_le_iff _ _).mpr (hInclHi row)
    rw [CReal.ofRat_add, CReal.ofRat_neg] at hLo; rw [CReal.ofRat_add] at hHi
    rw [cAbs_le_iff, hsplit]
    exact hBoxScalar _ _ _ _ _ _ hE_bds hw hLo hHi
  have hJ_inv_all : ∀ y : VecC m, InBox yStar rC y →
      (∃ J_inv : MatC m m, matMul (J_y y) J_inv = matId m ∧ matMul J_inv (J_y y) = matId m) ∧
      (∃ R_inv : MatC m m, matMul R R_inv = matId m ∧ matMul R_inv R = matId m) := by
    intro y hy
    have hJ_eq : J_y y = S_mat y y := by
      funext row col; exact (slvs2Dag_slope_diag_eq_deriv dag freeIdx _ (eqRoots row) col).symm
    have hJ_in : ∀ row col, CReal.inIv (J_y y row col) (slopeIv (eqRoots row) col) := by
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
    exact (derivSlvs2Dag_eq_fullDerivSlvs2Dag dag freeIdx _ (eqRoots row) col).symm
  rw [← hSubEq] at hJR hJL
  exact full_row_rank_and_dof (J_full y) freeIdx hInj hJR hJL

/-- **13-Op `SLVS2` High-`m` Parametric GD&T `#certifyBox` Theorem**. -/
theorem slvs2CertifyBox_parametric_krawczyk (dag : Slvs2Dag) (hValid : Slvs2DagValid dag)
    {m nGuards : Nat}
    (eqRoots : Fin m → Fin dag.nNodes)
    (guardRoots : Fin nGuards → Fin dag.nNodes)
    (freeIdx : Fin m → Fin dag.nVars) (hInj : Function.Injective freeIdx)
    (xStar xRad : VecC dag.nVars)
    (r : Fin m → Rat) (hr : ∀ c : Fin m, (0 : Rat) ≤ r c)
    (xIv : Fin dag.nVars → KrawIv)
    (valIv : Fin dag.nNodes → KrawIv)
    (slopeIv : Fin dag.nNodes → Fin m → KrawIv)
    (hProdInXIv : ∀ (p : VecC dag.nVars) (y : VecC m),
      InParamBox freeIdx xStar xRad p →
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y →
      ∀ k : Fin dag.nVars, CReal.inIv (embedActive p freeIdx y k) (xIv k))
    (hValIv : Slvs2DagStrictValIvOk dag xIv valIv)
    (hSlopeIv : Slvs2DagSlopeIvOk dag freeIdx valIv slopeIv)
    (R : MatC m m)
    (wIv : Fin m → KrawIv)
    (EIv : Fin m → Fin m → KrawIv)
    (κ : Rat) (hκ_lt : κ < 1)
    (hWUnif : ∀ p : VecC dag.nVars, InParamBox freeIdx xStar xRad p →
      ∀ row : Fin m, CReal.inIv
        (matVecMul R (fun i => evalSlvs2Dag dag p (eqRoots i)) row) (wIv row))
    (hE : ∀ M : MatC m m,
      (∀ row col, CReal.inIv (M row col) (slopeIv (eqRoots row) col)) →
      ∀ row col, CReal.inIv (matSub (matId m) (matMul R M) row col) (EIv row col))
    (hContr : ∀ row : Fin m, finSumRat (fun col => (EIv row col).absMax) ≤ κ)
    (hInclHi : ∀ row : Fin m,
      (wIv row).hi + finSumRat (fun col => (EIv row col).absMax * r col) ≤ r row)
    (hInclLo : ∀ row : Fin m,
      -(wIv row).lo + finSumRat (fun col => (EIv row col).absMax * r col) ≤ r row)
    (hGuards : ∀ j : Fin nGuards, (0 : Rat) < (valIv (guardRoots j)).lo) :
    let yStar : VecC m := fun c => xStar (freeIdx c)
    let rC : VecC m := fun c => CReal.ofRat (r c)
    ∀ p : VecC dag.nVars, InParamBox freeIdx xStar xRad p →
      let Fp : VecC m → VecC m := fun y row =>
        evalSlvs2Dag dag (embedActive p freeIdx y) (eqRoots row)
      let J_y_p : VecC m → MatC m m := fun y row col =>
        derivSlvs2Dag dag freeIdx (embedActive p freeIdx y) (eqRoots row) col
      let J_full_p : VecC m → MatC m dag.nVars := fun y row k =>
        fullDerivSlvs2Dag dag (embedActive p freeIdx y) (eqRoots row) k
      (∃ y_p : VecC m,
        (InBox yStar rC y_p ∧ ∀ row : Fin m, Fp y_p row = 0) ∧
        ∀ y' : VecC m, InBox yStar rC y' → (∀ row : Fin m, Fp y' row = 0) → y' = y_p) ∧
      (∀ y : VecC m, InBox yStar rC y →
        ∃ J_inv : MatC m m,
          matMul (J_y_p y) J_inv = matId m ∧ matMul J_inv (J_y_p y) = matId m) ∧
      (∃ R_inv : MatC m m, matMul R R_inv = matId m ∧ matMul R_inv R = matId m) ∧
      (∀ y : VecC m, InBox yStar rC y →
        (∀ b : VecC m, ∃ dx : VecC dag.nVars, matVecMul (J_full_p y) dx = b) ∧
        (∃ kerMap : VecC (dag.nVars - m) → VecC dag.nVars,
          (∀ dz, matVecMul (J_full_p y) (kerMap dz) = vecZero m) ∧
          (∀ dz, (fun k => kerMap dz (fixedIdx freeIdx hInj k)) = dz) ∧
          (∀ dx, matVecMul (J_full_p y) dx = vecZero m →
            kerMap (fun k => dx (fixedIdx freeIdx hInj k)) = dx) ∧
          (∀ dz1 dz2, kerMap (vecAdd dz1 dz2) = vecAdd (kerMap dz1) (kerMap dz2)) ∧
          (∀ a dz, kerMap (vecSmul a dz) = vecSmul a (kerMap dz)))) ∧
      (∀ (j : Fin nGuards) (y : VecC m), InBox yStar rC y →
        (0 : CReal) < evalSlvs2Dag dag (embedActive p freeIdx y) (guardRoots j)) := by
  intro yStar rC p hp
  have hpActive : (fun c => p (freeIdx c)) = yStar := funext hp.1
  have hKraw := slvs2Krawczyk_existence_uniqueness_dof dag hValid eqRoots freeIdx hInj
    p r hr xIv valIv slopeIv
    (fun y hy => hProdInXIv p y hp (by rwa [hpActive] at hy))
    hValIv hSlopeIv R wIv EIv κ hκ_lt
    (hWUnif p hp) hE hContr hInclHi hInclLo
  rw [hpActive] at hKraw
  obtain ⟨hExUniq, hReg, hRInv, hDof⟩ := hKraw
  refine ⟨hExUniq, hReg, hRInv, hDof, fun j y hy => ?_⟩
  have hEval := (slvs2Dag_iv_strict_eval_sound dag hValid xIv valIv hValIv
    (hProdInXIv p y hp hy)).2 (guardRoots j)
  have hPosLo : (0 : CReal) < CReal.ofRat (valIv (guardRoots j)).lo :=
    (CReal.ofRat_lt_iff 0 _).mpr (hGuards j)
  exact slvs2_creal_pos_of_pos_le hPosLo hEval.1

/-- **13-Op `SLVS2` Global Lipschitz Continuity of `p ↦ y*(p)`**. -/
theorem slvs2CertifyBox_root_lipschitz (dag : Slvs2Dag) (hValid : Slvs2DagValid dag)
    {m : Nat} (eqRoots : Fin m → Fin dag.nNodes)
    (freeIdx : Fin m → Fin dag.nVars) (hInj : Function.Injective freeIdx)
    (xStar xRad : VecC dag.nVars) (r : Fin m → Rat)
    (R : MatC m m)
    (JIv : Fin m → Fin m → KrawIv)
    (EIv : Fin m → Fin m → KrawIv)
    (κ : Rat) (hκ_lt : κ < 1)
    (L_p : CReal)
    (hDom : ∀ (p : VecC dag.nVars) (y : VecC m),
      InParamBox freeIdx xStar xRad p →
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y →
      Slvs2DagStrictDomainOk dag (embedActive p freeIdx y))
    (hJSlope : ∀ (p : VecC dag.nVars) (y1 y2 : VecC m),
      InParamBox freeIdx xStar xRad p →
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y1 →
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y2 →
      ∀ row col : Fin m,
        CReal.inIv
          (slopeSlvs2Dag dag freeIdx (embedActive p freeIdx y1)
            (embedActive p freeIdx y2) (eqRoots row) col)
          (JIv row col))
    (hE : ∀ M : MatC m m, (∀ row col, CReal.inIv (M row col) (JIv row col)) →
      ∀ row col, CReal.inIv (matSub (matId m) (matMul R M) row col) (EIv row col))
    (hContr : ∀ row : Fin m, finSumRat (fun col => (EIv row col).absMax) ≤ κ)
    (hSens : ∀ (y : VecC m) (p1 p2 : VecC dag.nVars),
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y →
      InParamBox freeIdx xStar xRad p1 → InParamBox freeIdx xStar xRad p2 →
      vecInfNorm (vecSub
        (fun row => evalSlvs2Dag dag (embedActive p1 freeIdx y) (eqRoots row))
        (fun row => evalSlvs2Dag dag (embedActive p2 freeIdx y) (eqRoots row))) ≤
        L_p * vecInfNorm (vecSub p1 p2))
    {p1 p2 : VecC dag.nVars} {y1 y2 : VecC m}
    (hp1 : InParamBox freeIdx xStar xRad p1) (hp2 : InParamBox freeIdx xStar xRad p2)
    (hy1 : InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y1)
    (hy2 : InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y2)
    (hRoot1 : ∀ row : Fin m, evalSlvs2Dag dag (embedActive p1 freeIdx y1) (eqRoots row) = 0)
    (hRoot2 : ∀ row : Fin m, evalSlvs2Dag dag (embedActive p2 freeIdx y2) (eqRoots row) = 0) :
    let κEff : Rat := max 0 κ
    vecInfNorm (vecSub y1 y2) ≤
      (matInfNorm R * L_p / (1 - CReal.ofRat κEff)) * vecInfNorm (vecSub p1 p2) := by
  intro κEff
  have hκ0 : (0 : CReal) ≤ CReal.ofRat κEff :=
    (CReal.ofRat_le_iff 0 _).mpr (by dsimp only [κEff]; grind)
  have hκ1 : CReal.ofRat κEff < 1 :=
    (CReal.ofRat_lt_iff κEff 1).mpr (by dsimp only [κEff]; grind)
  let S : MatC m m := fun row col =>
    slopeSlvs2Dag dag freeIdx (embedActive p1 freeIdx y1)
      (embedActive p1 freeIdx y2) (eqRoots row) col
  let F12 : VecC m := fun row => evalSlvs2Dag dag (embedActive p1 freeIdx y2) (eqRoots row)
  let F11 : VecC m := fun row => evalSlvs2Dag dag (embedActive p1 freeIdx y1) (eqRoots row)
  let F22 : VecC m := fun row => evalSlvs2Dag dag (embedActive p2 freeIdx y2) (eqRoots row)
  have hSlope : vecSub F12 F11 = matVecMul S (vecSub y2 y1) := by
    funext row
    have hAg : ∀ k : Fin dag.nVars, (¬ ∃ c : Fin m, freeIdx c = k) →
        embedActive p1 freeIdx y2 k = embedActive p1 freeIdx y1 k := by
      intro k hk; rw [embedActive_fixed _ _ _ hk, embedActive_fixed _ _ _ hk]
    have hsl := slvs2Dag_slope_identity dag hValid freeIdx hInj hAg
      (hDom p1 y1 hp1 hy1) (hDom p1 y2 hp1 hy2) (eqRoots row)
    unfold vecSub F12 F11 matVecMul S
    rw [hsl]
    refine finSumC_congr fun col => ?_
    rw [embedActive_free _ hInj y2 col, embedActive_free _ hInj y1 col]
  have hEqDiff : vecSub F12 F11 = vecSub F12 F22 := by
    funext row; unfold vecSub F11 F22; rw [hRoot1 row, hRoot2 row]
  let E : MatC m m := matSub (matId m) (matMul R S)
  have hDecomp : vecSub y2 y1 = vecAdd (matVecMul E (vecSub y2 y1))
      (matVecMul R (vecSub F12 F22)) := by
    rw [← hEqDiff, hSlope]
    funext row
    have hErow : matVecMul E (vecSub y2 y1) row =
        vecSub y2 y1 row - matVecMul R (matVecMul S (vecSub y2 y1)) row := by
      dsimp only [E]
      rw [matSub_vecMul, matId_vecMul, matMul_vecMul]; rfl
    unfold vecAdd
    rw [hErow]
    exact slvs2_vec_sub_decomp (a := y2 row) (b := y1 row)
      (c := matVecMul R (matVecMul S (vecSub y2 y1)) row)
  have hEnorm : matInfNorm E ≤ CReal.ofRat κEff := by
    apply matInfNorm_le hκ0
    intro row
    have hrow : finSumC (fun col => cAbs (E row col)) ≤
        finSumC (fun col => CReal.ofRat (EIv row col).absMax) :=
      finSumC_le fun col => cAbs_le_of_inIv (hE S (hJSlope p1 y1 y2 hp1 hy1 hy2) row col)
    rw [finSumC_ofRat] at hrow
    have hκle : finSumRat (fun col => (EIv row col).absMax) ≤ κEff :=
      Rat.le_trans (hContr row) (by dsimp only [κEff]; grind)
    exact CReal.le_trans hrow ((CReal.ofRat_le_iff _ _).mpr hκle)
  have hNorm1 : vecInfNorm (vecSub y2 y1) ≤
      vecInfNorm (matVecMul E (vecSub y2 y1)) + vecInfNorm (matVecMul R (vecSub F12 F22)) := by
    conv => lhs; rw [hDecomp]
    exact vecInfNorm_add_le _ _
  have hTerm1 : vecInfNorm (matVecMul E (vecSub y2 y1)) ≤
      CReal.ofRat κEff * vecInfNorm (vecSub y2 y1) :=
    CReal.le_trans (vecInfNorm_matVecMul_le E _)
      (CReal.mul_le_mul_of_nonneg_right hEnorm (vecInfNorm_nonneg _))
  have hTerm2 : vecInfNorm (matVecMul R (vecSub F12 F22)) ≤
      matInfNorm R * (L_p * vecInfNorm (vecSub p1 p2)) :=
    CReal.le_trans (vecInfNorm_matVecMul_le R _)
      (CReal.mul_le_mul_of_nonneg_left (hSens y2 p1 p2 hy2 hp1 hp2) (matInfNorm_nonneg R))
  have hCombined : vecInfNorm (vecSub y2 y1) ≤
      CReal.ofRat κEff * vecInfNorm (vecSub y2 y1) +
        matInfNorm R * (L_p * vecInfNorm (vecSub p1 p2)) :=
    CReal.le_trans hNorm1
      (CReal.le_trans (CReal.add_le_add_right _ hTerm1) (CReal.add_le_add_left _ hTerm2))
  rw [vecInfNorm_sub_comm y1 y2]
  exact slvs2_lipschitz_rearrange hκ1 hCombined

/-- Uniform parameter sensitivity from fixed-parameter slopes on 13-op `Slvs2Dag`. -/
theorem slvs2_param_sensitivity_of_dag_slopes (dag : Slvs2Dag) (hValid : Slvs2DagValid dag)
    {m : Nat} (eqRoots : Fin m → Fin dag.nNodes)
    (freeIdx : Fin m → Fin dag.nVars) (hInj : Function.Injective freeIdx)
    (xStar xRad : VecC dag.nVars) (r : Fin m → Rat)
    (xIv : Fin dag.nVars → KrawIv)
    (valIv : Fin dag.nNodes → KrawIv)
    (paramSlopeIv : Fin dag.nNodes → Fin (dag.nVars - m) → KrawIv)
    (L_p : Rat) (hLp0 : (0 : Rat) ≤ L_p)
    (hProdInXIv : ∀ (p : VecC dag.nVars) (y : VecC m),
      InParamBox freeIdx xStar xRad p →
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y →
      ∀ k : Fin dag.nVars, CReal.inIv (embedActive p freeIdx y k) (xIv k))
    (hValIv : Slvs2DagStrictValIvOk dag xIv valIv)
    (hParamSlopeIv : Slvs2DagSlopeIvOk dag (fixedIdx freeIdx hInj) valIv paramSlopeIv)
    (hLpBound : ∀ row : Fin m,
      finSumRat (fun k : Fin (dag.nVars - m) => (paramSlopeIv (eqRoots row) k).absMax) ≤ L_p) :
    ∀ (y : VecC m) (p1 p2 : VecC dag.nVars),
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y →
      InParamBox freeIdx xStar xRad p1 → InParamBox freeIdx xStar xRad p2 →
      vecInfNorm (vecSub
        (fun row => evalSlvs2Dag dag (embedActive p1 freeIdx y) (eqRoots row))
        (fun row => evalSlvs2Dag dag (embedActive p2 freeIdx y) (eqRoots row))) ≤
        CReal.ofRat L_p * vecInfNorm (vecSub p1 p2) := by
  intro y p1 p2 hy hp1 hp2
  have hLpC : (0 : CReal) ≤ CReal.ofRat L_p := (CReal.ofRat_le_iff 0 L_p).mpr hLp0
  apply vecInfNorm_le (CReal.mul_nonneg hLpC (vecInfNorm_nonneg _))
  intro row
  have hAgree : ∀ i : Fin dag.nVars,
      (¬ ∃ k : Fin (dag.nVars - m), fixedIdx freeIdx hInj k = i) →
      embedActive p1 freeIdx y i = embedActive p2 freeIdx y i := by
    intro i hi
    rcases free_or_fixed freeIdx hInj i with ⟨c, rfl⟩ | hfix
    · rw [embedActive_free p1 hInj y c, embedActive_free p2 hInj y c]
    · exact absurd hfix hi
  have hDom1 := (slvs2Dag_iv_strict_eval_sound dag hValid xIv valIv hValIv
    (hProdInXIv p1 y hp1 hy)).1
  have hDom2 := (slvs2Dag_iv_strict_eval_sound dag hValid xIv valIv hValIv
    (hProdInXIv p2 y hp2 hy)).1
  have hsl := slvs2Dag_slope_identity dag hValid (fixedIdx freeIdx hInj)
    (fixedIdx_injective freeIdx hInj) hAgree hDom2 hDom1 (eqRoots row)
  unfold vecSub; rw [hsl]
  have hSumLe : cAbs (finSumC (fun k : Fin (dag.nVars - m) =>
        slopeSlvs2Dag dag (fixedIdx freeIdx hInj) (embedActive p2 freeIdx y)
          (embedActive p1 freeIdx y) (eqRoots row) k *
          (embedActive p1 freeIdx y (fixedIdx freeIdx hInj k) -
           embedActive p2 freeIdx y (fixedIdx freeIdx hInj k)))) ≤
      finSumC (fun k : Fin (dag.nVars - m) =>
        CReal.ofRat (paramSlopeIv (eqRoots row) k).absMax * vecInfNorm (vecSub p1 p2)) := by
    refine CReal.le_trans (cAbs_finSumC_le _) (finSumC_le fun k => ?_)
    rw [cAbs_mul]
    have hSk := (slvs2Dag_iv_slope_sound dag hValid (fixedIdx freeIdx hInj) xIv valIv paramSlopeIv
      hValIv hParamSlopeIv (hProdInXIv p2 y hp2 hy) (hProdInXIv p1 y hp1 hy) (eqRoots row) k).1
    have hSbd : cAbs (slopeSlvs2Dag dag (fixedIdx freeIdx hInj) (embedActive p2 freeIdx y)
        (embedActive p1 freeIdx y) (eqRoots row) k) ≤
        CReal.ofRat (paramSlopeIv (eqRoots row) k).absMax := cAbs_le_of_inIv hSk
    have hnotFree : ¬ ∃ c : Fin m, freeIdx c = fixedIdx freeIdx hInj k := by
      rintro ⟨c, hc⟩; exact fixedIdx_disjoint freeIdx hInj c k hc
    rw [embedActive_fixed p1 freeIdx y hnotFree, embedActive_fixed p2 freeIdx y hnotFree]
    have hDiff : cAbs (p1 (fixedIdx freeIdx hInj k) - p2 (fixedIdx freeIdx hInj k)) ≤
        vecInfNorm (vecSub p1 p2) :=
      cAbs_le_vecInfNorm (vecSub p1 p2) (fixedIdx freeIdx hInj k)
    have hA0 : (0 : CReal) ≤ CReal.ofRat (paramSlopeIv (eqRoots row) k).absMax :=
      (CReal.ofRat_le_iff 0 _).mpr (KrawIv.absMax_nonneg _)
    exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_right hSbd (cAbs_nonneg _))
      (CReal.mul_le_mul_of_nonneg_left hDiff hA0)
  rw [finSumC_mul_right, finSumC_ofRat] at hSumLe
  exact CReal.le_trans hSumLe
    (CReal.mul_le_mul_of_nonneg_right ((CReal.ofRat_le_iff _ _).mpr (hLpBound row))
      (vecInfNorm_nonneg _))

/-- **Master 13-Op `SLVS2` `#certifyBox` Sheet-Persistence Theorem**. -/
theorem slvs2CertifyBox_root_sheet (dag : Slvs2Dag) (hValid : Slvs2DagValid dag)
    {m nGuards : Nat}
    (eqRoots : Fin m → Fin dag.nNodes)
    (guardRoots : Fin nGuards → Fin dag.nNodes)
    (freeIdx : Fin m → Fin dag.nVars) (hInj : Function.Injective freeIdx)
    (xStar xRad : VecC dag.nVars)
    (r : Fin m → Rat) (hr : ∀ c : Fin m, (0 : Rat) ≤ r c)
    (xIv : Fin dag.nVars → KrawIv)
    (valIv : Fin dag.nNodes → KrawIv)
    (slopeIv : Fin dag.nNodes → Fin m → KrawIv)
    (paramSlopeIv : Fin dag.nNodes → Fin (dag.nVars - m) → KrawIv)
    (hProdInXIv : ∀ (p : VecC dag.nVars) (y : VecC m),
      InParamBox freeIdx xStar xRad p →
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y →
      ∀ k : Fin dag.nVars, CReal.inIv (embedActive p freeIdx y k) (xIv k))
    (hValIv : Slvs2DagStrictValIvOk dag xIv valIv)
    (hSlopeIv : Slvs2DagSlopeIvOk dag freeIdx valIv slopeIv)
    (hParamSlopeIv : Slvs2DagSlopeIvOk dag (fixedIdx freeIdx hInj) valIv paramSlopeIv)
    (R : MatC m m)
    (wIv : Fin m → KrawIv)
    (EIv : Fin m → Fin m → KrawIv)
    (κ L_p : Rat) (hκ_lt : κ < 1) (hLp0 : (0 : Rat) ≤ L_p)
    (hWUnif : ∀ p : VecC dag.nVars, InParamBox freeIdx xStar xRad p →
      ∀ row : Fin m, CReal.inIv
        (matVecMul R (fun i => evalSlvs2Dag dag p (eqRoots i)) row) (wIv row))
    (hE : ∀ M : MatC m m,
      (∀ row col, CReal.inIv (M row col) (slopeIv (eqRoots row) col)) →
      ∀ row col, CReal.inIv (matSub (matId m) (matMul R M) row col) (EIv row col))
    (hContr : ∀ row : Fin m, finSumRat (fun col => (EIv row col).absMax) ≤ κ)
    (hInclHi : ∀ row : Fin m,
      (wIv row).hi + finSumRat (fun col => (EIv row col).absMax * r col) ≤ r row)
    (hInclLo : ∀ row : Fin m,
      -(wIv row).lo + finSumRat (fun col => (EIv row col).absMax * r col) ≤ r row)
    (hLpBound : ∀ row : Fin m,
      finSumRat (fun k : Fin (dag.nVars - m) => (paramSlopeIv (eqRoots row) k).absMax) ≤ L_p)
    (hGuards : ∀ j : Fin nGuards, (0 : Rat) < (valIv (guardRoots j)).lo) :
    let yStar : VecC m := fun c => xStar (freeIdx c)
    let rC : VecC m := fun c => CReal.ofRat (r c)
    let κEff : Rat := max 0 κ
    ∃ ySheet : VecC dag.nVars → VecC m,
      (∀ p : VecC dag.nVars, InParamBox freeIdx xStar xRad p →
        InBox yStar rC (ySheet p) ∧
        (∀ row : Fin m, evalSlvs2Dag dag (embedActive p freeIdx (ySheet p)) (eqRoots row) = 0) ∧
        (∀ y' : VecC m, InBox yStar rC y' →
          (∀ row : Fin m, evalSlvs2Dag dag (embedActive p freeIdx y') (eqRoots row) = 0) →
          y' = ySheet p) ∧
        (∀ j : Fin nGuards,
          (0 : CReal) < evalSlvs2Dag dag (embedActive p freeIdx (ySheet p)) (guardRoots j))) ∧
      (∀ p1 p2 : VecC dag.nVars,
        InParamBox freeIdx xStar xRad p1 → InParamBox freeIdx xStar xRad p2 →
        vecInfNorm (vecSub (ySheet p1) (ySheet p2)) ≤
          (matInfNorm R * CReal.ofRat L_p / (1 - CReal.ofRat κEff)) *
            vecInfNorm (vecSub p1 p2)) := by
  intro yStar rC κEff
  have hParam := slvs2CertifyBox_parametric_krawczyk dag hValid eqRoots guardRoots freeIdx hInj
    xStar xRad r hr xIv valIv slopeIv hProdInXIv hValIv hSlopeIv R wIv EIv κ hκ_lt
    hWUnif hE hContr hInclHi hInclLo hGuards
  have hEx : ∀ p : VecC dag.nVars,
      ∃ y : VecC m,
        InParamBox freeIdx xStar xRad p →
        InBox yStar rC y ∧
        (∀ row : Fin m, evalSlvs2Dag dag (embedActive p freeIdx y) (eqRoots row) = 0) ∧
        (∀ y' : VecC m, InBox yStar rC y' →
          (∀ row : Fin m, evalSlvs2Dag dag (embedActive p freeIdx y') (eqRoots row) = 0) →
          y' = y) ∧
        (∀ j : Fin nGuards,
          (0 : CReal) < evalSlvs2Dag dag (embedActive p freeIdx y) (guardRoots j)) := by
    intro p
    by_cases hp : InParamBox freeIdx xStar xRad p
    · obtain ⟨⟨y_p, ⟨hyBox, hyRoot⟩, hUniq⟩, _, _, _, hGd⟩ := hParam p hp
      exact ⟨y_p, fun _ => ⟨hyBox, hyRoot, hUniq, fun j => hGd j y_p hyBox⟩⟩
    · exact ⟨yStar, fun h => absurd h hp⟩
  let ySheet : VecC dag.nVars → VecC m := fun p => Classical.choose (hEx p)
  have hySpec : ∀ p, InParamBox freeIdx xStar xRad p →
      InBox yStar rC (ySheet p) ∧
      (∀ row : Fin m, evalSlvs2Dag dag (embedActive p freeIdx (ySheet p)) (eqRoots row) = 0) ∧
      (∀ y' : VecC m, InBox yStar rC y' →
        (∀ row : Fin m, evalSlvs2Dag dag (embedActive p freeIdx y') (eqRoots row) = 0) →
        y' = ySheet p) ∧
      (∀ j : Fin nGuards,
        (0 : CReal) < evalSlvs2Dag dag (embedActive p freeIdx (ySheet p)) (guardRoots j)) :=
    fun p hp => Classical.choose_spec (hEx p) hp
  have hSens := slvs2_param_sensitivity_of_dag_slopes dag hValid eqRoots freeIdx hInj xStar xRad r
    xIv valIv paramSlopeIv L_p hLp0 hProdInXIv hValIv hParamSlopeIv hLpBound
  refine ⟨ySheet, hySpec, fun p1 p2 hp1 hp2 => ?_⟩
  have h1 := hySpec p1 hp1
  have h2 := hySpec p2 hp2
  exact slvs2CertifyBox_root_lipschitz dag hValid eqRoots freeIdx hInj xStar xRad r R
    (fun row col => slopeIv (eqRoots row) col) EIv κ hκ_lt (CReal.ofRat L_p)
    (fun p y hp hy => (slvs2Dag_iv_strict_eval_sound dag hValid xIv valIv hValIv
      (hProdInXIv p y hp hy)).1)
    (fun p y1 y2 hp hy1 hy2 row col =>
      (slvs2Dag_iv_slope_sound dag hValid freeIdx xIv valIv slopeIv hValIv hSlopeIv
        (hProdInXIv p y1 hp hy1) (hProdInXIv p y2 hp hy2) (eqRoots row) col).1)
    hE hContr hSens hp1 hp2 h1.1 h2.1 h1.2.1 h2.2.1

end

/-! ## 4. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 evalSlvs2Dag_ofSlvsDag
#assert_std3 derivSlvs2Dag_ofSlvsDag
#assert_std3 slvs2Dag_slope_diag_eq_deriv
#assert_std3 derivSlvs2Dag_eq_fullDerivSlvs2Dag
#assert_std3 slvs2Dag_slope_identity
#assert_std3 slvs2Dag_iv_eval_sound
#assert_std3 slvs2Dag_iv_strict_eval_sound
#assert_std3 slvs2Dag_iv_slope_sound
#assert_std3 slvs2Krawczyk_existence_uniqueness_dof
#assert_std3 slvs2CertifyBox_parametric_krawczyk
#assert_std3 slvs2CertifyBox_root_lipschitz
#assert_std3 slvs2_param_sensitivity_of_dag_slopes
#assert_std3 slvs2CertifyBox_root_sheet

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs
