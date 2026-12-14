/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.CRealMat
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.KrawczykMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# High-`m` Parametric GD&T `#certifyBox` Theory & Sheet-Persistence over `CReal`
  (`NumOpt/Slvs/Spec/CertifyBox.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, zero Brouwer topology) parametric Krawczyk certification
theory for arbitrary constraint dimension `m` and arbitrary tolerance-parameter dimension
`d = nVars - m`, certifying **zero sketch flips** and **universal GD&T guard feasibility**
across an entire tolerance box `[P]` simultaneously:

1. **Parametric Tolerance Box Model (`InParamBox`, `InProductBox`)**:
   - Models fixed-parameter perturbations `p ∈ [P]`
     (`∀ k ∉ range(freeIdx), |p k - xStar k| ≤ xRad k`)
     holding active base coordinates at `yStar`, together with optional GD&T feasibility
     inequality guards `guardRoots : Fin nGuards → Fin dag.nNodes` (`g_j(y, p) > 0`).
2. **Main Parametric Certification Theorem (`certifyBox_parametric_krawczyk`)**:
   - Uniform interval Krawczyk hypotheses over the product box `[Y] × [P]` plus strict lower
     positivity `0 < (valIv (guardRoots j)).lo` certify simultaneously for **EVERY** `p ∈ [P]`:
     - Existence & uniqueness of an exact mathematical root `y*(p) ∈ [Y]` with `F(y*(p), p) = 0`,
     - Nonsingularity of `J_y(y, p)` everywhere on `[Y]` (no fold singularities / branch flips),
     - Exact `DOF = dag.nVars - m` linear isomorphism `VecC (nVars - m) ≃ ker(J_full(y, p))`,
     - Strict feasibility `g_j(y, p) > 0` for all `j < nGuards` and all `y ∈ [Y]` (in particular
       at the exact root `y*(p)`).
3. **Sheet-Persistence / Global Lipschitz Continuity (`certifyBox_root_lipschitz`,
   `param_sensitivity_of_dag_slopes`, `certifyBox_root_sheet`)**:
   - Proves that the unique root map `p ↦ y*(p)` on `[P]` is globally Lipschitz continuous:
       `‖y*(p₁) - y*(p₂)‖_∞ ≤ (‖R‖_∞ * L_p / (1 - κ)) * ‖p₁ - p₂‖_∞`
     for all `p₁, p₂ ∈ [P]`, where `L_p` is either supplied abstractly or derived directly from
     `dag_slope_identity` over the fixed-parameter coordinates `fixedIdx freeIdx hInj`.
   - Together with uniform invertibility of `J_y(y, p)` on `[Y] × [P]`, this formally rules out
     branch jumps and sketch flips across high-`m` parametric GD&T tolerance boxes: any continuous
     parameter path `t ↦ p(t)` in `[P]` induces a unique continuous (in fact Lipschitz) solution
     sheet `t ↦ y*(p(t))` remaining strictly inside `[Y]` without ever encountering a fold
     singularity `det J_y = 0`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Spec

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs

/-! ## 1. Parametric Tolerance Box & Product Box Model -/

@[expose] public section

/-- Parametric tolerance box `[P]` around base assignment `xStar` with fixed-parameter half-widths
`xRad`: active coordinates stay at `xStar (freeIdx c)`, while every fixed parameter coordinate
`k ∉ range(freeIdx)` varies arbitrarily within `|p k - xStar k| ≤ xRad k`. -/
def InParamBox {m n : Nat} (freeIdx : Fin m → Fin n) (xStar xRad : VecC n) (p : VecC n) : Prop :=
  (∀ c : Fin m, p (freeIdx c) = xStar (freeIdx c)) ∧
  (∀ k : Fin n, (¬ ∃ c : Fin m, freeIdx c = k) → cAbs (p k - xStar k) ≤ xRad k)

/-- Combined product box `[Y] × [P]` represented as coordinatewise `KrawIv` bounds around a
rational center `xStarQ` with active radii `r` and parameter radii `xRad`. -/
noncomputable def productBoxIv {m n : Nat} (freeIdx : Fin m → Fin n)
    (xStarQ : Fin n → Rat) (r : Fin m → Rat) (xRad : Fin n → Rat) : Fin n → KrawIv :=
  fun k => open Classical in
    if h : ∃ c : Fin m, freeIdx c = k then
      let c := Classical.choose h
      ⟨xStarQ k - r c, xStarQ k + r c⟩
    else
      ⟨xStarQ k - xRad k, xStarQ k + xRad k⟩

end

public section

/-- The nominal point `xStar` belongs to `InParamBox` whenever `0 ≤ xRad k` on fixed coords. -/
theorem inParamBox_self {m n : Nat} (freeIdx : Fin m → Fin n)
    (xStar xRad : VecC n)
    (hxRad : ∀ k : Fin n, (¬ ∃ c : Fin m, freeIdx c = k) → (0 : CReal) ≤ xRad k) :
    InParamBox freeIdx xStar xRad xStar := by
  refine ⟨fun _ => rfl, fun k hk => ?_⟩
  rw [CReal.sub_self, cAbs_zero]
  exact hxRad k hk

/-- Combining any `y ∈ [Y]` and `p ∈ [P]` via `embedActive p freeIdx y` lands inside the
coordinatewise product interval `productBoxIv`. -/
theorem embedActive_in_productBoxIv {m n : Nat}
    (freeIdx : Fin m → Fin n) (hInj : Function.Injective freeIdx)
    (xStarQ : Fin n → Rat) (r : Fin m → Rat) (xRad : Fin n → Rat)
    {y : VecC m} {p : VecC n}
    (hy : InBox (fun c => CReal.ofRat (xStarQ (freeIdx c))) (fun c => CReal.ofRat (r c)) y)
    (hp : InParamBox freeIdx (fun k => CReal.ofRat (xStarQ k))
      (fun k => CReal.ofRat (xRad k)) p) :
    ∀ k : Fin n, CReal.inIv (embedActive p freeIdx y k) (productBoxIv freeIdx xStarQ r xRad k) := by
  intro k
  unfold productBoxIv
  by_cases hex : ∃ c : Fin m, freeIdx c = k
  · simp only [hex, ↓reduceDIte]
    let c0 := Classical.choose hex
    have hc0 : freeIdx c0 = k := Classical.choose_spec hex
    have hval : embedActive p freeIdx y k = y c0 := by
      rw [← hc0]; exact embedActive_free p hInj y c0
    rw [hval]
    have hbd := cAbs_le_iff.mp (hy c0)
    dsimp only at hbd
    rw [hc0] at hbd
    unfold CReal.inIv
    rw [CReal.ofRat_sub, CReal.ofRat_add]
    have h1 := hbd.1; have h2 := hbd.2
    exact ⟨by clear hc0 hval hy hp hInj hbd h2; grind,
           by clear hc0 hval hy hp hInj hbd h1; grind⟩
  · simp only [hex, ↓reduceDIte]
    rw [embedActive_fixed p freeIdx y hex]
    have hbd := cAbs_le_iff.mp (hp.2 k hex)
    unfold CReal.inIv
    rw [CReal.ofRat_sub, CReal.ofRat_add]
    clear hex hy hp hInj; grind

/-- Any reduced parameter vector `z ∈ InBox zStar zRad` embeds into `InParamBox` via
`combineFreeFixed`. -/
theorem combineFreeFixed_inParamBox {m n : Nat}
    (freeIdx : Fin m → Fin n) (hInj : Function.Injective freeIdx)
    (xStar xRad : VecC n) (z : VecC (n - m))
    (hz : InBox (fun k => xStar (fixedIdx freeIdx hInj k))
      (fun k => xRad (fixedIdx freeIdx hInj k)) z) :
    InParamBox freeIdx xStar xRad
      (combineFreeFixed freeIdx hInj (fun c => xStar (freeIdx c)) z) := by
  refine ⟨fun c => combineFreeFixed_free freeIdx hInj _ z c, fun i hi => ?_⟩
  rcases free_or_fixed freeIdx hInj i with hex | ⟨k, rfl⟩
  · exact absurd hex hi
  · rw [combineFreeFixed_fixed freeIdx hInj _ z k]
    exact hz k

end

/-! ## 2. Main Parametric GD&T `#certifyBox` Theorem (`certifyBox_parametric_krawczyk`) -/

private theorem creal_pos_of_pos_le {a b : CReal} (ha : (0 : CReal) < a) (hab : a ≤ b) :
    (0 : CReal) < b := by
  grind

public section

/-- **High-`m` Parametric GD&T `#certifyBox` Theorem (`certifyBox_parametric_krawczyk`)**:
If uniform interval Krawczyk bounds hold over the product box `[Y] × [P]` (with `valIv` and
`slopeIv` sound on `[Y] × [P]`, `wIv` enclosing `R * F(y*, p)` uniformly for all `p ∈ [P]`,
`EIv` enclosing `I - R * M` for all `M ∈ slopeIv`, contraction `κ < 1`, centered inclusion
`K([Y], [P]) ⊆ [Y]`, and `0 < (valIv (guardRoots j)).lo` for every GD&T guard `j`), then for
**EVERY** parameter realization `p ∈ [P]` simultaneously:
1. There exists a **unique** exact root `y_p ∈ [Y]` with `F(y_p, p) = 0`;
2. `J_y(y, p)` is two-sided invertible for **every** `y ∈ [Y]` (zero fold singularities);
3. `R` is two-sided invertible;
4. Exact `DOF = dag.nVars - m` (`J_full(y, p)` surjective with `ker ≃ VecC (nVars - m)`)
   for **every** `y ∈ [Y]` (in particular at `y_p`);
5. Strict GD&T guard feasibility `g_j(y, p) > 0` for **every** `j < nGuards` and **every**
   `y ∈ [Y]` (in particular `g_j(y_p, p) > 0` at the exact root!). -/
theorem certifyBox_parametric_krawczyk (dag : SlvsDag) (hValid : SlvsDagValid dag)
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
    (hValIv : DagStrictValIvOk dag xIv valIv)
    (hSlopeIv : DagSlopeIvOk dag freeIdx valIv slopeIv)
    (R : MatC m m)
    (wIv : Fin m → KrawIv)
    (EIv : Fin m → Fin m → KrawIv)
    (κ : Rat) (hκ_lt : κ < 1)
    (hWUnif : ∀ p : VecC dag.nVars, InParamBox freeIdx xStar xRad p →
      ∀ row : Fin m, CReal.inIv
        (matVecMul R (fun i => evalDag dag p (eqRoots i)) row) (wIv row))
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
        evalDag dag (embedActive p freeIdx y) (eqRoots row)
      let J_y_p : VecC m → MatC m m := fun y row col =>
        derivDag dag freeIdx (embedActive p freeIdx y) (eqRoots row) col
      let J_full_p : VecC m → MatC m dag.nVars := fun y row k =>
        fullDerivDag dag (embedActive p freeIdx y) (eqRoots row) k
      -- (1) Existence & Uniqueness of exact root `y_p ∈ [Y]`
      (∃ y_p : VecC m,
        (InBox yStar rC y_p ∧ ∀ row : Fin m, Fp y_p row = 0) ∧
        ∀ y' : VecC m, InBox yStar rC y' → (∀ row : Fin m, Fp y' row = 0) → y' = y_p) ∧
      -- (2) Non-singularity everywhere on `[Y]`
      (∀ y : VecC m, InBox yStar rC y →
        ∃ J_inv : MatC m m,
          matMul (J_y_p y) J_inv = matId m ∧ matMul J_inv (J_y_p y) = matId m) ∧
      -- (3) Invertibility of `R`
      (∃ R_inv : MatC m m, matMul R R_inv = matId m ∧ matMul R_inv R = matId m) ∧
      -- (4) Exact `DOF = dag.nVars - m` everywhere on `[Y]`
      (∀ y : VecC m, InBox yStar rC y →
        (∀ b : VecC m, ∃ dx : VecC dag.nVars, matVecMul (J_full_p y) dx = b) ∧
        (∃ kerMap : VecC (dag.nVars - m) → VecC dag.nVars,
          (∀ dz, matVecMul (J_full_p y) (kerMap dz) = vecZero m) ∧
          (∀ dz, (fun k => kerMap dz (fixedIdx freeIdx hInj k)) = dz) ∧
          (∀ dx, matVecMul (J_full_p y) dx = vecZero m →
            kerMap (fun k => dx (fixedIdx freeIdx hInj k)) = dx) ∧
          (∀ dz1 dz2, kerMap (vecAdd dz1 dz2) = vecAdd (kerMap dz1) (kerMap dz2)) ∧
          (∀ a dz, kerMap (vecSmul a dz) = vecSmul a (kerMap dz)))) ∧
      -- (5) Strict GD&T guard feasibility everywhere on `[Y]`
      (∀ (j : Fin nGuards) (y : VecC m), InBox yStar rC y →
        (0 : CReal) < evalDag dag (embedActive p freeIdx y) (guardRoots j)) := by
  intro yStar rC p hp
  have hpActive : (fun c => p (freeIdx c)) = yStar := funext hp.1
  have hKraw := krawczyk_existence_uniqueness_dof dag hValid eqRoots freeIdx hInj
    p r hr xIv valIv slopeIv
    (fun y hy => hProdInXIv p y hp (by rwa [hpActive] at hy))
    hValIv hSlopeIv R wIv EIv κ hκ_lt
    (hWUnif p hp) hE hContr hInclHi hInclLo
  rw [hpActive] at hKraw
  obtain ⟨hExUniq, hReg, hRInv, hDof⟩ := hKraw
  refine ⟨hExUniq, hReg, hRInv, hDof, fun j y hy => ?_⟩
  have hEval := (dag_iv_strict_eval_sound dag hValid xIv valIv hValIv
    (hProdInXIv p y hp hy)).2 (guardRoots j)
  have hPosLo : (0 : CReal) < CReal.ofRat (valIv (guardRoots j)).lo :=
    (CReal.ofRat_lt_iff 0 _).mpr (hGuards j)
  exact creal_pos_of_pos_le hPosLo hEval.1

end

/-! ## 3. Sheet-Persistence & Global Lipschitz Continuity of `p ↦ y*(p)` -/

private theorem lipschitz_rearrange_scalar {d κ rNorm Lp dp : CReal}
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

private theorem vec_sub_decomp_scalar {a b c : CReal} :
    a - b = (a - b - c) + c := by
  grind

public section

/-- **Sheet-Persistence / Global Lipschitz Continuity Theorem (`certifyBox_root_lipschitz`)**:
For any two parameter realizations `p₁, p₂ ∈ [P]` and exact roots `y₁, y₂ ∈ [Y]` satisfying
`F(y₁, p₁) = 0` and `F(y₂, p₂) = 0`, if the active Krawczyk contraction `‖I - R * S_y‖_∞ ≤ κ < 1`
and uniform parameter sensitivity `‖F(y, p₁) - F(y, p₂)‖_∞ ≤ L_p * ‖p₁ - p₂‖_∞` hold on `[Y] × [P]`,
then:
`‖y₁ - y₂‖_∞ ≤ (‖R‖_∞ * L_p / (1 - max 0 κ)) * ‖p₁ - p₂‖_∞`.

Combined with uniform nonsingularity of `J_y(y, p)` on `[Y] × [P]`, this formally certifies
that the solution branch `p ↦ y*(p)` is a single continuous (Lipschitz) sheet over the entire
GD&T tolerance box `[P]` with zero sketch flips! -/
theorem certifyBox_root_lipschitz (dag : SlvsDag) (hValid : SlvsDagValid dag)
    {m : Nat} (eqRoots : Fin m → Fin dag.nNodes)
    (freeIdx : Fin m → Fin dag.nVars) (hInj : Function.Injective freeIdx)
    (xStar xRad : VecC dag.nVars)
    (r : Fin m → Rat)
    (R : MatC m m)
    (JIv : Fin m → Fin m → KrawIv)
    (EIv : Fin m → Fin m → KrawIv)
    (κ : Rat) (hκ_lt : κ < 1)
    (L_p : CReal)
    (hDom : ∀ (p : VecC dag.nVars) (y : VecC m),
      InParamBox freeIdx xStar xRad p →
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y →
      DagStrictDomainOk dag (embedActive p freeIdx y))
    (hJSlope : ∀ (p : VecC dag.nVars) (y1 y2 : VecC m),
      InParamBox freeIdx xStar xRad p →
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y1 →
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y2 →
      ∀ row col : Fin m,
        CReal.inIv
          (slopeDag dag freeIdx (embedActive p freeIdx y1)
            (embedActive p freeIdx y2) (eqRoots row) col)
          (JIv row col))
    (hE : ∀ M : MatC m m, (∀ row col, CReal.inIv (M row col) (JIv row col)) →
      ∀ row col, CReal.inIv (matSub (matId m) (matMul R M) row col) (EIv row col))
    (hContr : ∀ row : Fin m, finSumRat (fun col => (EIv row col).absMax) ≤ κ)
    (hSens : ∀ (y : VecC m) (p1 p2 : VecC dag.nVars),
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y →
      InParamBox freeIdx xStar xRad p1 → InParamBox freeIdx xStar xRad p2 →
      vecInfNorm (vecSub
        (fun row => evalDag dag (embedActive p1 freeIdx y) (eqRoots row))
        (fun row => evalDag dag (embedActive p2 freeIdx y) (eqRoots row))) ≤
        L_p * vecInfNorm (vecSub p1 p2))
    {p1 p2 : VecC dag.nVars} {y1 y2 : VecC m}
    (hp1 : InParamBox freeIdx xStar xRad p1) (hp2 : InParamBox freeIdx xStar xRad p2)
    (hy1 : InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y1)
    (hy2 : InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y2)
    (hRoot1 : ∀ row : Fin m, evalDag dag (embedActive p1 freeIdx y1) (eqRoots row) = 0)
    (hRoot2 : ∀ row : Fin m, evalDag dag (embedActive p2 freeIdx y2) (eqRoots row) = 0) :
    let κEff : Rat := max 0 κ
    vecInfNorm (vecSub y1 y2) ≤
      (matInfNorm R * L_p / (1 - CReal.ofRat κEff)) * vecInfNorm (vecSub p1 p2) := by
  intro κEff
  have hκ0 : (0 : CReal) ≤ CReal.ofRat κEff :=
    (CReal.ofRat_le_iff 0 _).mpr (by dsimp only [κEff]; grind)
  have hκ1 : CReal.ofRat κEff < 1 :=
    (CReal.ofRat_lt_iff κEff 1).mpr (by dsimp only [κEff]; grind)
  let S : MatC m m := fun row col =>
    slopeDag dag freeIdx (embedActive p1 freeIdx y1)
      (embedActive p1 freeIdx y2) (eqRoots row) col
  let F12 : VecC m := fun row => evalDag dag (embedActive p1 freeIdx y2) (eqRoots row)
  let F11 : VecC m := fun row => evalDag dag (embedActive p1 freeIdx y1) (eqRoots row)
  let F22 : VecC m := fun row => evalDag dag (embedActive p2 freeIdx y2) (eqRoots row)
  have hSlope : vecSub F12 F11 = matVecMul S (vecSub y2 y1) := by
    funext row
    have hAg : ∀ k : Fin dag.nVars, (¬ ∃ c : Fin m, freeIdx c = k) →
        embedActive p1 freeIdx y2 k = embedActive p1 freeIdx y1 k := by
      intro k hk; rw [embedActive_fixed _ _ _ hk, embedActive_fixed _ _ _ hk]
    have hsl := dag_slope_identity dag hValid freeIdx hInj hAg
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
    exact vec_sub_decomp_scalar (a := y2 row) (b := y1 row)
      (c := matVecMul R (matVecMul S (vecSub y2 y1)) row)
  have hEnorm : matInfNorm E ≤ CReal.ofRat κEff := by
    apply matInfNorm_le hκ0
    intro row
    have hrow : finSumC (fun col => cAbs (E row col)) ≤
        finSumC (fun col => CReal.ofRat (EIv row col).absMax) :=
      finSumC_le fun col =>
        cAbs_le_of_inIv (hE S (hJSlope p1 y1 y2 hp1 hy1 hy2) row col)
    rw [finSumC_ofRat] at hrow
    have hκle : finSumRat (fun col => (EIv row col).absMax) ≤ κEff :=
      Rat.le_trans (hContr row) (by dsimp only [κEff]; grind)
    exact CReal.le_trans hrow ((CReal.ofRat_le_iff _ _).mpr hκle)
  have hNorm1 : vecInfNorm (vecSub y2 y1) ≤
      vecInfNorm (matVecMul E (vecSub y2 y1)) +
      vecInfNorm (matVecMul R (vecSub F12 F22)) := by
    conv => lhs; rw [hDecomp]
    exact vecInfNorm_add_le _ _
  have hTerm1 : vecInfNorm (matVecMul E (vecSub y2 y1)) ≤
      CReal.ofRat κEff * vecInfNorm (vecSub y2 y1) :=
    CReal.le_trans (vecInfNorm_matVecMul_le E (vecSub y2 y1))
      (CReal.mul_le_mul_of_nonneg_right hEnorm (vecInfNorm_nonneg _))
  have hTerm2 : vecInfNorm (matVecMul R (vecSub F12 F22)) ≤
      matInfNorm R * (L_p * vecInfNorm (vecSub p1 p2)) :=
    CReal.le_trans (vecInfNorm_matVecMul_le R (vecSub F12 F22))
      (CReal.mul_le_mul_of_nonneg_left (hSens y2 p1 p2 hy2 hp1 hp2) (matInfNorm_nonneg R))
  have hCombined : vecInfNorm (vecSub y2 y1) ≤
      CReal.ofRat κEff * vecInfNorm (vecSub y2 y1) +
      matInfNorm R * (L_p * vecInfNorm (vecSub p1 p2)) :=
    CReal.le_trans hNorm1
      (CReal.le_trans (CReal.add_le_add_right _ hTerm1) (CReal.add_le_add_left _ hTerm2))
  rw [vecInfNorm_sub_comm y1 y2]
  exact lipschitz_rearrange_scalar hκ1 hCombined

/-- Derive the uniform parameter sensitivity bound `L_p` directly from `dag_slope_identity`
and `DagSlopeIvOk` over the fixed-parameter coordinates `fixedIdx freeIdx hInj`. -/
theorem param_sensitivity_of_dag_slopes (dag : SlvsDag) (hValid : SlvsDagValid dag)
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
    (hValIv : DagStrictValIvOk dag xIv valIv)
    (hParamSlopeIv : DagSlopeIvOk dag (fixedIdx freeIdx hInj) valIv paramSlopeIv)
    (hLpBound : ∀ row : Fin m,
      finSumRat (fun k : Fin (dag.nVars - m) =>
        (paramSlopeIv (eqRoots row) k).absMax) ≤ L_p) :
    ∀ (y : VecC m) (p1 p2 : VecC dag.nVars),
      InBox (fun c => xStar (freeIdx c)) (fun c => CReal.ofRat (r c)) y →
      InParamBox freeIdx xStar xRad p1 → InParamBox freeIdx xStar xRad p2 →
      vecInfNorm (vecSub
        (fun row => evalDag dag (embedActive p1 freeIdx y) (eqRoots row))
        (fun row => evalDag dag (embedActive p2 freeIdx y) (eqRoots row))) ≤
        CReal.ofRat L_p * vecInfNorm (vecSub p1 p2) := by
  intro y p1 p2 hy hp1 hp2
  have hLpC : (0 : CReal) ≤ CReal.ofRat L_p := (CReal.ofRat_le_iff 0 _).mpr hLp0
  apply vecInfNorm_le (CReal.mul_nonneg hLpC (vecInfNorm_nonneg _))
  intro row
  have hDom1 := (dag_iv_strict_eval_sound dag hValid xIv valIv hValIv (hProdInXIv p1 y hp1 hy)).1
  have hDom2 := (dag_iv_strict_eval_sound dag hValid xIv valIv hValIv (hProdInXIv p2 y hp2 hy)).1
  have hAg : ∀ i : Fin dag.nVars,
      (¬ ∃ k : Fin (dag.nVars - m), fixedIdx freeIdx hInj k = i) →
      embedActive p1 freeIdx y i = embedActive p2 freeIdx y i := by
    intro i hi
    rcases free_or_fixed freeIdx hInj i with ⟨c, rfl⟩ | hex
    · rw [embedActive_free p1 hInj y c, embedActive_free p2 hInj y c]
    · exact absurd hex hi
  have hsl := dag_slope_identity dag hValid (fixedIdx freeIdx hInj)
    (fixedIdx_injective freeIdx hInj) hAg hDom2 hDom1 (eqRoots row)
  unfold vecSub
  rw [hsl]
  have h1 := cAbs_finSumC_le (fun k : Fin (dag.nVars - m) =>
    slopeDag dag (fixedIdx freeIdx hInj) (embedActive p2 freeIdx y)
      (embedActive p1 freeIdx y) (eqRoots row) k *
    (embedActive p1 freeIdx y (fixedIdx freeIdx hInj k) -
     embedActive p2 freeIdx y (fixedIdx freeIdx hInj k)))
  have h2 : finSumC (fun k : Fin (dag.nVars - m) =>
      cAbs (slopeDag dag (fixedIdx freeIdx hInj) (embedActive p2 freeIdx y)
        (embedActive p1 freeIdx y) (eqRoots row) k *
      (embedActive p1 freeIdx y (fixedIdx freeIdx hInj k) -
       embedActive p2 freeIdx y (fixedIdx freeIdx hInj k)))) ≤
      finSumC (fun k : Fin (dag.nVars - m) =>
        CReal.ofRat (paramSlopeIv (eqRoots row) k).absMax * vecInfNorm (vecSub p1 p2)) := by
    refine finSumC_le fun k => ?_
    rw [cAbs_mul]
    have hnf : ¬ ∃ c : Fin m, freeIdx c = fixedIdx freeIdx hInj k := by
      rintro ⟨c, hc⟩; exact fixedIdx_disjoint freeIdx hInj c k hc
    rw [embedActive_fixed p1 freeIdx y hnf, embedActive_fixed p2 freeIdx y hnf]
    have hslIn := (dag_iv_slope_sound dag hValid (fixedIdx freeIdx hInj) xIv valIv paramSlopeIv
      hValIv hParamSlopeIv (hProdInXIv p2 y hp2 hy) (hProdInXIv p1 y hp1 hy)
      (eqRoots row) k).1
    have hAbsS := cAbs_le_of_inIv hslIn
    have hAbsP : cAbs (p1 (fixedIdx freeIdx hInj k) - p2 (fixedIdx freeIdx hInj k)) ≤
        vecInfNorm (vecSub p1 p2) :=
      cAbs_le_vecInfNorm (vecSub p1 p2) (fixedIdx freeIdx hInj k)
    have hS0 : (0 : CReal) ≤ CReal.ofRat (paramSlopeIv (eqRoots row) k).absMax :=
      (CReal.ofRat_le_iff 0 _).mpr (KrawIv.absMax_nonneg _)
    exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_right hAbsS (cAbs_nonneg _))
      (CReal.mul_le_mul_of_nonneg_left hAbsP hS0)
  rw [finSumC_mul_right, finSumC_ofRat] at h2
  have h3 := CReal.mul_le_mul_of_nonneg_right
    ((CReal.ofRat_le_iff _ _).mpr (hLpBound row)) (vecInfNorm_nonneg (vecSub p1 p2))
  exact CReal.le_trans h1 (CReal.le_trans h2 h3)

/-- **Self-Contained DAG-Level Sheet-Persistence & Lipschitz Root-Map Theorem**:
Combines `certifyBox_parametric_krawczyk` + `param_sensitivity_of_dag_slopes` +
`certifyBox_root_lipschitz` to construct a certified global root map
`ySheet : (p : VecC dag.nVars) → InParamBox freeIdx xStar xRad p → VecC m`
that simultaneously satisfies box containment, exact root equations, uniqueness,
strict GD&T guard feasibility, AND global Lipschitz continuity across ALL pairs
`(p₁, p₂) ∈ [P] × [P]` (with uniform nonsingularity & exact `DOF = nVars - m` exported
under the same hypotheses by `certifyBox_parametric_krawczyk`)! -/
theorem certifyBox_root_sheet (dag : SlvsDag) (hValid : SlvsDagValid dag)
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
    (hValIv : DagStrictValIvOk dag xIv valIv)
    (hSlopeIv : DagSlopeIvOk dag freeIdx valIv slopeIv)
    (hParamSlopeIv : DagSlopeIvOk dag (fixedIdx freeIdx hInj) valIv paramSlopeIv)
    (R : MatC m m)
    (wIv : Fin m → KrawIv)
    (EIv : Fin m → Fin m → KrawIv)
    (κ L_p : Rat) (hκ_lt : κ < 1) (hLp0 : (0 : Rat) ≤ L_p)
    (hWUnif : ∀ p : VecC dag.nVars, InParamBox freeIdx xStar xRad p →
      ∀ row : Fin m, CReal.inIv
        (matVecMul R (fun i => evalDag dag p (eqRoots i)) row) (wIv row))
    (hE : ∀ M : MatC m m,
      (∀ row col, CReal.inIv (M row col) (slopeIv (eqRoots row) col)) →
      ∀ row col, CReal.inIv (matSub (matId m) (matMul R M) row col) (EIv row col))
    (hContr : ∀ row : Fin m, finSumRat (fun col => (EIv row col).absMax) ≤ κ)
    (hInclHi : ∀ row : Fin m,
      (wIv row).hi + finSumRat (fun col => (EIv row col).absMax * r col) ≤ r row)
    (hInclLo : ∀ row : Fin m,
      -(wIv row).lo + finSumRat (fun col => (EIv row col).absMax * r col) ≤ r row)
    (hLpBound : ∀ row : Fin m,
      finSumRat (fun k : Fin (dag.nVars - m) =>
        (paramSlopeIv (eqRoots row) k).absMax) ≤ L_p)
    (hGuards : ∀ j : Fin nGuards, (0 : Rat) < (valIv (guardRoots j)).lo) :
    let yStar : VecC m := fun c => xStar (freeIdx c)
    let rC : VecC m := fun c => CReal.ofRat (r c)
    let κEff : Rat := max 0 κ
    ∃ ySheet : VecC dag.nVars → VecC m,
      (∀ p, InParamBox freeIdx xStar xRad p →
        InBox yStar rC (ySheet p) ∧
        (∀ row : Fin m, evalDag dag (embedActive p freeIdx (ySheet p)) (eqRoots row) = 0) ∧
        (∀ y', InBox yStar rC y' →
          (∀ row : Fin m, evalDag dag (embedActive p freeIdx y') (eqRoots row) = 0) →
          y' = ySheet p) ∧
        (∀ j : Fin nGuards,
          (0 : CReal) < evalDag dag (embedActive p freeIdx (ySheet p)) (guardRoots j))) ∧
      (∀ p1 p2, InParamBox freeIdx xStar xRad p1 → InParamBox freeIdx xStar xRad p2 →
        vecInfNorm (vecSub (ySheet p1) (ySheet p2)) ≤
          (matInfNorm R * CReal.ofRat L_p / (1 - CReal.ofRat κEff)) *
            vecInfNorm (vecSub p1 p2)) := by
  intro yStar rC κEff
  have hAll := certifyBox_parametric_krawczyk dag hValid eqRoots guardRoots freeIdx hInj
    xStar xRad r hr xIv valIv slopeIv hProdInXIv hValIv hSlopeIv R wIv EIv κ hκ_lt
    hWUnif hE hContr hInclHi hInclLo hGuards
  have hSens := param_sensitivity_of_dag_slopes dag hValid eqRoots freeIdx hInj
    xStar xRad r xIv valIv paramSlopeIv L_p hLp0 hProdInXIv hValIv hParamSlopeIv hLpBound
  let ySheet : VecC dag.nVars → VecC m := fun p =>
    open Classical in
    if hp : InParamBox freeIdx xStar xRad p then Classical.choose (hAll p hp).1
    else yStar
  have hSheetSpec : ∀ p (hp : InParamBox freeIdx xStar xRad p),
      (InBox yStar rC (ySheet p) ∧
       ∀ row : Fin m, evalDag dag (embedActive p freeIdx (ySheet p)) (eqRoots row) = 0) ∧
      ∀ y', InBox yStar rC y' →
        (∀ row : Fin m, evalDag dag (embedActive p freeIdx y') (eqRoots row) = 0) →
        y' = ySheet p := fun p hp => by
    have hEq : ySheet p = Classical.choose (hAll p hp).1 := by
      dsimp only [ySheet]; simp only [hp, ↓reduceDIte]
    rw [hEq]
    exact Classical.choose_spec (hAll p hp).1
  refine ⟨ySheet, fun p hp => ?_, fun p1 p2 hp1 hp2 => ?_⟩
  · have hs := hSheetSpec p hp
    exact ⟨hs.1.1, hs.1.2, hs.2, fun j => (hAll p hp).2.2.2.2 j (ySheet p) hs.1.1⟩
  · have hs1 := hSheetSpec p1 hp1
    have hs2 := hSheetSpec p2 hp2
    exact certifyBox_root_lipschitz dag hValid eqRoots freeIdx hInj xStar xRad r R
      (fun row col => slopeIv (eqRoots row) col) EIv κ hκ_lt (CReal.ofRat L_p)
      (fun p y hp hy => (dag_iv_strict_eval_sound dag hValid xIv valIv hValIv
        (hProdInXIv p y hp hy)).1)
      (fun p y1 y2 hp hy1 hy2 row col =>
        (dag_iv_slope_sound dag hValid freeIdx xIv valIv slopeIv hValIv hSlopeIv
          (hProdInXIv p y1 hp hy1) (hProdInXIv p y2 hp hy2) (eqRoots row) col).1)
      hE hContr hSens hp1 hp2 hs1.1.1 hs2.1.1 hs1.1.2 hs2.1.2

end

/-! ## 4. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 inParamBox_self
#assert_std3 embedActive_in_productBoxIv
#assert_std3 combineFreeFixed_inParamBox
#assert_std3 certifyBox_parametric_krawczyk
#assert_std3 certifyBox_root_lipschitz
#assert_std3 param_sensitivity_of_dag_slopes
#assert_std3 certifyBox_root_sheet

end LeanQbe.T.Examples.NumOpt.Slvs.Spec
