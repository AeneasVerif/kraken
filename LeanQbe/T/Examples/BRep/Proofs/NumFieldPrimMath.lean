/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Spec.NumFieldPrim
import LeanQbe.T.Examples.BRep.Proofs.NumFieldMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure D5 Dynamic-Splitting & Squarefree Number-Field Algebra (`BRep/Proofs/NumFieldPrimMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) algebraic bridge for generalized `BREP_NF_PRIMITIVE`
(`1 ≤ deg ≤ 16`, squarefree possibly reducible `M(z) ∈ ℚ[z]` with `M(θ) = 0`) and D5 dynamic
splitting:
* Ring closure and reduction soundness (`nfp_add_wf`, `nfp_sub_wf`, `nfp_neg_wf`,
  `nfp_mul_deg1_wf`, `nfp_rem_sound`, `nfp_mul_rem_sound`) without assuming irreducibility.
* Exact GCD/cofactor factorization (`nfp_d5_cofactor_exact`, `nfp_d5_cofactor_bounds`),
  squarefree coprimality (`nfp_d5_cofactor_coprime`, `nfp_d5_factors_coprime`), monic GCD
  uniqueness (`nfp_gcd_eq_one_of_coprime`), and certified root/zero-divisor splitting
  (`nfp_d5_factor_split_eval`, `nfp_gcd_full_eval_zero`, `nfp_xgcd_rem_inv_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Arbitrary-Degree Ring & Reduction Lemmas (No Irreducibility Required) -/

public theorem nfp_add_wf {F : NumFieldRef} {A B : FmpqPoly}
    (hA : NumFieldPrimElemWf F A) (hB : NumFieldPrimElemWf F B) :
    NumFieldPrimElemWf F (qPolyAdd A B) := by
  refine ⟨qPolyIsNormal_add A B, ?_⟩
  have hlen := qPolyAdd_length_le A B
  have := hA.2; have := hB.2
  omega

public theorem nfp_sub_wf {F : NumFieldRef} {A B : FmpqPoly}
    (hA : NumFieldPrimElemWf F A) (hB : NumFieldPrimElemWf F B) :
    NumFieldPrimElemWf F (qPolySub A B) := by
  refine ⟨qPolyIsNormal_sub A B, ?_⟩
  have hlen := qPolySub_length_le A B
  have := hA.2; have := hB.2
  omega

public theorem nfp_neg_wf {F : NumFieldRef} {A : FmpqPoly}
    (hA : NumFieldPrimElemWf F A) :
    NumFieldPrimElemWf F (qPolyNeg A) := by
  refine ⟨qPolyIsNormal_neg A, ?_⟩
  unfold qPolyNeg
  have hlen := qPolyNormalise_length_le (A.map (- ·))
  simp only [List.length_map] at hlen
  have := hA.2
  omega

public theorem nfp_mul_deg1_wf {F : NumFieldRef} {A B : FmpqPoly}
    (hdeg : F.minPoly.length ≤ 2)
    (hA : NumFieldPrimElemWf F A) (hB : NumFieldPrimElemWf F B) :
    NumFieldPrimElemWf F (qPolyMul A B) := by
  refine ⟨qPolyIsNormal_mul A B, ?_⟩
  have hle := qPolyMul_length_le A B hA.1 hB.1
  have := hA.2; have := hB.2
  split at hle <;> omega

public theorem nfp_rem_sound {F : NumFieldRef} {A Qp Rp : FmpqPoly}
    (hF : NumFieldPrimWf F) (hdiv : qPolyDivremSpec Qp Rp A F.minPoly) :
    NumFieldPrimElemWf F Rp ∧
    evalNumFieldElem F Rp = evalNumFieldElem F A := by
  rcases hdiv with ⟨_, _, hRnorm, hRlen, hEq⟩
  have hMnorm : qPolyNormalise F.minPoly = F.minPoly := hF.1.1.symm
  have hMge2 : 2 ≤ F.minPoly.length := hF.2.1
  rw [hMnorm] at hRlen hEq
  have hRwf : NumFieldPrimElemWf F Rp := ⟨hRnorm, by
    rcases hRlen with rfl | hlt
    · simp; omega
    · exact hlt⟩
  refine ⟨hRwf, ?_⟩
  have hev := congrArg (evalNumFieldElem F) hEq
  rw [evalNumFieldElem_normalise, evalNumFieldElem_add, evalNumFieldElem_mul] at hev
  have hM0 : evalNumFieldElem F F.minPoly = (0 : CReal) := hF.2.2.2.2
  rw [hM0] at hev
  grind

public theorem nfp_mul_rem_sound {F : NumFieldRef} {A B Qp Rp : FmpqPoly}
    (hF : NumFieldPrimWf F) (hdiv : qPolyDivremSpec Qp Rp (qPolyMul A B) F.minPoly) :
    NumFieldPrimElemWf F Rp ∧
    evalNumFieldElem F Rp = evalNumFieldElem F A * evalNumFieldElem F B := by
  obtain ⟨hRwf, hRev⟩ := nfp_rem_sound hF hdiv
  rw [evalNumFieldElem_mul] at hRev
  exact ⟨hRwf, hRev⟩

/-! ## 2. D5 Divisibility, Cofactor Exactness, & Squarefree Coprimality -/

private theorem qPolyMul_nil_left (b : FmpqPoly) : qPolyMul [] b = [] := rfl

private theorem qPolyMul_nil_right (a : FmpqPoly) : qPolyMul a [] = [] := by
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
  intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_nil]; simp only [cMul_eq]; grind

private theorem qPolyDivides_normalise_left {d a : FmpqPoly} :
    qPolyDivides (qPolyNormalise d) a ↔ qPolyDivides d a := by
  constructor <;> rintro ⟨q, hq⟩ <;> refine ⟨q, ?_⟩ <;> rw [hq] <;>
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _) <;>
    intro z <;> rw [evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_normalise]

private theorem creal_mul_eq_zero_left {a b : CReal} (hm : a * b = 0) (hb : b ≠ 0) : a = 0 := by
  have h1 := congrArg (· * b⁻¹) hm
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hb, CReal.mul_one] at h1
  have h0 : (0 : CReal) * b⁻¹ = 0 := by grind
  exact h1.trans h0

private theorem creal_mul_eq_zero_right {a b : CReal} (hm : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  rw [CReal.mul_comm] at hm
  exact creal_mul_eq_zero_left hm ha

public theorem nfp_monic_len1_eq_one {G : FmpqPoly}
    (hM : qPolyIsMonic G) (hLen : G.length = 1) : G = qPolyOne := by
  rcases hM with ⟨hNorm, hNe, hLead⟩
  cases G with
  | nil => exact absurd rfl hNe
  | cons c cs =>
    cases cs with
    | cons _ _ => simp at hLen
    | nil =>
      have hc : qPolyLead [c] = c := by
        rw [qPolyLead_eq_getD hNorm hNe]; rfl
      rw [hc] at hLead
      subst hLead; rfl

public theorem nfp_eval_zero_of_dvd {F : NumFieldRef} {G A : FmpqPoly}
    (hdvd : qPolyDivides G A) (hG0 : evalNumFieldElem F G = (0 : CReal)) :
    evalNumFieldElem F A = (0 : CReal) := by
  rcases hdvd with ⟨u, hu⟩
  have hev := congrArg (evalNumFieldElem F) hu
  rw [evalNumFieldElem_normalise, evalNumFieldElem_mul, hG0] at hev
  grind

public theorem nfp_gcd_monic_of_right_ne {G A M : FmpqPoly}
    (hMne : qPolyNormalise M ≠ []) (hgcd : qPolyIsGcd G A M) : qPolyIsMonic G := by
  rcases hgcd.2.1 with ⟨_, hM0, _⟩ | hmonic
  · exact absurd hM0 hMne
  · exact hmonic

public theorem nfp_gcd_full_eval_zero {F : NumFieldRef} {G A : FmpqPoly}
    (hF : NumFieldPrimWf F) (hgcd : qPolyIsGcd G A F.minPoly)
    (hGe : F.minPoly.length ≤ G.length) :
    evalNumFieldElem F A = (0 : CReal) := by
  have hMnorm : qPolyIsNormal F.minPoly := hF.1.1
  have hMne : F.minPoly ≠ [] := hF.1.2.1
  have hGmon : qPolyIsMonic G :=
    nfp_gcd_monic_of_right_ne (by rwa [← hMnorm]) hgcd
  rcases hgcd.2.2.2.1 with ⟨u, hu⟩
  rw [← hMnorm] at hu
  let u' := qPolyNormalise u
  have huEq : F.minPoly = qPolyMul u' G := by
    rw [hu]
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
    intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_normalise]
  have hu'Ne : u' ≠ [] := by
    intro h0; rw [h0, qPolyMul_nil_left] at huEq; exact hMne huEq
  have hlen : F.minPoly.length = u'.length + G.length - 1 := by
    rw [huEq]; exact qPolyMul_length_eq (qPolyIsNormal_normalise u) hGmon.1 hu'Ne hGmon.2.1
  have hu'Pos : 1 ≤ u'.length := by
    cases h : u' with | nil => exact absurd h hu'Ne | cons _ _ => simp
  have hu'Len1 : u'.length = 1 := by omega
  have hG0 : evalNumFieldElem F G = (0 : CReal) := by
    cases h : u' with
    | nil => simp [h] at hu'Len1
    | cons c cs =>
      cases cs with
      | cons _ _ => simp [h] at hu'Len1
      | nil =>
        have hcNe : c ≠ 0 := by
          have hn := qPolyIsNormal_last_ne_zero (qPolyIsNormal_normalise u) hu'Ne
          simp only [u'] at h
          rw [h] at hn; simpa using hn
        rw [h] at huEq
        have hev := congrArg (evalNumFieldElem F) huEq
        rw [evalNumFieldElem_mul, evalNumFieldElem_singleton] at hev
        have hM0 : evalNumFieldElem F F.minPoly = (0 : CReal) := hF.2.2.2.2
        rw [hM0] at hev
        have hcR : CReal.ofRat c ≠ (0 : CReal) := by
          intro h0
          by_cases hlt : c < 0
          · have h1 : CReal.ofRat c < (0 : CReal) := (CReal.ofRat_lt_iff c 0).mpr hlt
            rw [h0] at h1; grind
          · have hgt : (0 : Rat) < c := by grind
            have h1 : (0 : CReal) < CReal.ofRat c := (CReal.ofRat_lt_iff 0 c).mpr hgt
            rw [h0] at h1; grind
        exact creal_mul_eq_zero_right hev.symm hcR
  exact nfp_eval_zero_of_dvd hgcd.2.2.1 hG0

public theorem nfp_d5_cofactor_exact {M G Qp Rp : FmpqPoly}
    (hM : qPolyIsNormal M) (hG : qPolyIsNormal G)
    (hdvd : qPolyDivides G M) (hdiv : qPolyDivremSpec Qp Rp M G) :
    Rp = [] ∧ M = qPolyMul Qp G := by
  rcases hdvd with ⟨u, hu⟩
  rcases hdiv with ⟨_, _, hRnorm, hRlen, hEq⟩
  rw [← hM] at hu hEq
  rw [← hG] at hRlen hEq
  have hRpEq : Rp = qPolyMul (qPolySub u Qp) G := by
    apply qPoly_eq_of_normal_evalC hRnorm (qPolyIsNormal_mul _ _)
    intro z
    have h1 := congrArg (fun p => evalQPolyComplex p z) hu
    have h2 := congrArg (fun p => evalQPolyComplex p z) hEq
    rw [evalQPolyComplex_mul] at h1
    rw [evalQPolyComplex_add, evalQPolyComplex_mul] at h2
    rw [evalQPolyComplex_mul, evalQPolyComplex_sub]
    simp only [cAdd_eq, cSub_eq, cMul_eq] at h1 h2 ⊢
    grind
  have hRpNil : Rp = [] := by
    by_cases h0 : Rp = []
    · exact h0
    · have hGdvdR : qPolyDivides G Rp := ⟨qPolySub u Qp, by rw [← hRnorm]; exact hRpEq⟩
      have hle := qPolyDivides_length_le hG hRnorm h0 hGdvdR
      rcases hRlen with h | hlt
      · exact absurd h h0
      · omega
  refine ⟨hRpNil, ?_⟩
  rw [hRpNil] at hEq
  rw [hEq]
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) (qPolyIsNormal_mul _ _)
  intro z; rw [evalQPolyComplex_add, evalQPolyComplex_nil]; simp only [cAdd_eq]; grind

public theorem nfp_d5_cofactor_bounds {M G Qp : FmpqPoly}
    (hG : qPolyIsNormal G) (hQ : qPolyIsNormal Qp)
    (hGge2 : 2 ≤ G.length) (hGlt : G.length < M.length) (hEq : M = qPolyMul Qp G) :
    Qp ≠ [] ∧ 2 ≤ Qp.length ∧ Qp.length < M.length := by
  have hQne : Qp ≠ [] := by
    intro h0; rw [h0, qPolyMul_nil_left] at hEq; rw [hEq] at hGlt; simp at hGlt
  have hGne : G ≠ [] := by intro h0; rw [h0] at hGge2; simp at hGge2
  have hlen := qPolyMul_length_eq hQ hG hQne hGne
  rw [← hEq] at hlen
  exact ⟨hQne, by omega, by omega⟩

public theorem nfp_d5_nonzero_of_mul_eq_minPoly {F : NumFieldRef} {G Qp : FmpqPoly}
    (hF : NumFieldPrimWf F) (hEq : qPolyMul Qp G = F.minPoly) :
    G ≠ [] ∧ Qp ≠ [] := by
  have hMne : F.minPoly ≠ [] := hF.1.2.1
  constructor
  · intro h0; rw [h0, qPolyMul_nil_right] at hEq; exact hMne hEq.symm
  · intro h0; rw [h0, qPolyMul_nil_left] at hEq; exact hMne hEq.symm

public theorem nfp_d5_factor_split_eval {F : NumFieldRef} {G Qp : FmpqPoly}
    (hF : NumFieldPrimWf F) (hEq : qPolyMul Qp G = F.minPoly) :
    (evalNumFieldElem F G ≠ (0 : CReal) → evalNumFieldElem F Qp = (0 : CReal)) ∧
    (evalNumFieldElem F Qp ≠ (0 : CReal) → evalNumFieldElem F G = (0 : CReal)) := by
  have hm : evalNumFieldElem F Qp * evalNumFieldElem F G = (0 : CReal) := by
    rw [← evalNumFieldElem_mul, hEq]
    exact hF.2.2.2.2
  exact ⟨fun hGne => creal_mul_eq_zero_left hm hGne,
         fun hQne => creal_mul_eq_zero_right hm hQne⟩

public theorem nfp_d5_eval_pos_ne_zero {F : NumFieldRef} {cs : FmpzPoly} {den : Nat}
    (hden : 0 < den) (hpos : (0 : CReal) < (evalZPolyC cs (F.theta, (0 : CReal))).1) :
    evalNumFieldElem F (qPolyOfZPoly cs den) ≠ (0 : CReal) := by
  have h := nf_sgn_of_pos_num (F := F) hden hpos
  intro h0; rw [h0] at h; grind

public theorem nfp_d5_eval_neg_ne_zero {F : NumFieldRef} {cs : FmpzPoly} {den : Nat}
    (hden : 0 < den) (hneg : (evalZPolyC cs (F.theta, (0 : CReal))).1 < (0 : CReal)) :
    evalNumFieldElem F (qPolyOfZPoly cs den) ≠ (0 : CReal) := by
  have h := nf_sgn_of_neg_num (F := F) hden hneg
  intro h0; rw [h0] at h; grind

public theorem nfp_d5_cofactor_coprime {M A G Qp : FmpqPoly}
    (hSqf : qPolySquarefree M) (hM : qPolyIsNormal M) (hMne : M ≠ [])
    (hgcd : qPolyIsGcd G A M) (hEq : M = qPolyMul Qp G) :
    qPolyIsGcd qPolyOne A Qp := by
  have h1m : qPolyIsMonic qPolyOne := ⟨qPolyIsNormal_one, by simp [qPolyOne], rfl⟩
  refine ⟨qPolyIsNormal_one, Or.inr h1m, qPolyDivides_one A, qPolyDivides_one Qp, ?_⟩
  intro D hDA hDQ
  let D' := qPolyNormalise D
  have hD'norm : qPolyIsNormal D' := qPolyIsNormal_normalise D
  have hD'A : qPolyDivides D' A := qPolyDivides_normalise_left.mpr hDA
  have hD'Q : qPolyDivides D' Qp := qPolyDivides_normalise_left.mpr hDQ
  rcases hD'Q with ⟨u, hu⟩
  have hD'M : qPolyDivides D' M := by
    refine ⟨qPolyMul u G, ?_⟩
    rw [← hM, hEq]
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
    intro z
    have huz := congrArg (fun p => evalQPolyComplex p z) hu
    rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at huz
    rw [evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_mul, huz]; grind
  have hD'G : qPolyDivides D' G := hgcd.2.2.2.2 D' hD'A hD'M
  rcases hD'G with ⟨v, hv⟩
  have hD2M : qPolyDivides (qPolyMul D' D') M := by
    refine ⟨qPolyMul u v, ?_⟩
    rw [← hM, hEq]
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
    intro z
    have huz := congrArg (fun p => evalQPolyComplex p z) hu
    have hvz := congrArg (fun p => evalQPolyComplex p z) hv
    rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at huz hvz
    rw [evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_mul,
        evalQPolyComplex_mul, huz, hvz]; grind
  have hNotGe2 : ¬ (2 ≤ D'.length) := fun hge2 => hSqf D' hD'norm hge2 hD2M
  have hD'Ne : D' ≠ [] := by
    intro h0
    rcases hD'M with ⟨w, hw⟩
    rw [← hM, h0, qPolyMul_nil_right] at hw
    exact hMne hw
  have hD'Pos : 1 ≤ D'.length := by
    cases h : D' with | nil => exact absurd h hD'Ne | cons _ _ => simp
  have hD'Len1 : D'.length = 1 := by omega
  exact qPolyDivides_normalise_left.mp (qPolyDivides_const_one hD'norm hD'Len1)

public theorem nfp_d5_factors_coprime {M G Qp : FmpqPoly}
    (hSqf : qPolySquarefree M) (hM : qPolyIsNormal M) (hMne : M ≠ [])
    (hEq : M = qPolyMul Qp G) :
    qPolyIsGcd qPolyOne G Qp := by
  have h1m : qPolyIsMonic qPolyOne := ⟨qPolyIsNormal_one, by simp [qPolyOne], rfl⟩
  refine ⟨qPolyIsNormal_one, Or.inr h1m, qPolyDivides_one G, qPolyDivides_one Qp, ?_⟩
  intro D hDG hDQ
  let D' := qPolyNormalise D
  have hD'norm : qPolyIsNormal D' := qPolyIsNormal_normalise D
  rcases qPolyDivides_normalise_left.mpr hDG with ⟨v, hv⟩
  rcases qPolyDivides_normalise_left.mpr hDQ with ⟨u, hu⟩
  have hD2M : qPolyDivides (qPolyMul D' D') M := by
    refine ⟨qPolyMul u v, ?_⟩
    rw [← hM, hEq]
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
    intro z
    have huz := congrArg (fun p => evalQPolyComplex p z) hu
    have hvz := congrArg (fun p => evalQPolyComplex p z) hv
    rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at huz hvz
    rw [evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_mul,
        evalQPolyComplex_mul, huz, hvz]; grind
  have hNotGe2 : ¬ (2 ≤ D'.length) := fun hge2 => hSqf D' hD'norm hge2 hD2M
  have hD'Ne : D' ≠ [] := by
    intro h0
    rcases hD2M with ⟨w, hw⟩
    rw [← hM, h0, qPolyMul_nil_right, qPolyMul_nil_right] at hw
    exact hMne hw
  have hD'Pos : 1 ≤ D'.length := by
    cases h : D' with | nil => exact absurd h hD'Ne | cons _ _ => simp
  have hD'Len1 : D'.length = 1 := by omega
  exact qPolyDivides_normalise_left.mp (qPolyDivides_const_one hD'norm hD'Len1)

public theorem nfp_gcd_eq_one_of_coprime {G A B : FmpqPoly}
    (hBne : qPolyNormalise B ≠ []) (hCop : qPolyIsGcd qPolyOne A B) (hG : qPolyIsGcd G A B) :
    G = qPolyOne := by
  have hGmon : qPolyIsMonic G := nfp_gcd_monic_of_right_ne hBne hG
  have hGdvd1 : qPolyDivides G qPolyOne := hCop.2.2.2.2 G hG.2.2.1 hG.2.2.2.1
  have hle : G.length ≤ qPolyOne.length :=
    qPolyDivides_length_le hGmon.1 qPolyIsNormal_one (by simp [qPolyOne]) hGdvd1
  have hpos : 1 ≤ G.length := by
    cases h : G with | nil => exact absurd h hGmon.2.1 | cons _ _ => simp
  exact nfp_monic_len1_eq_one hGmon (by simp [qPolyOne] at hle; omega)

public theorem nfp_xgcd_rem_inv_sound {F : NumFieldRef} {A M S T K Inv : FmpqPoly}
    (hMnorm : qPolyIsNormal M) (hMge2 : 2 ≤ M.length) (hMle : M.length ≤ F.minPoly.length)
    (hM0 : evalNumFieldElem F M = (0 : CReal))
    (hxgcd : qPolyXgcdSpec qPolyOne S T A M)
    (hdiv : qPolyDivremSpec K Inv S M) :
    NumFieldPrimElemWf F Inv ∧
    evalNumFieldElem F A * evalNumFieldElem F Inv = (1 : CReal) := by
  rcases hdiv with ⟨_, _, hInorm, hIlen, hSeq⟩
  rw [← hMnorm] at hIlen hSeq
  have hIwf : NumFieldPrimElemWf F Inv := ⟨hInorm, by
    rcases hIlen with rfl | hlt
    · simp; omega
    · omega⟩
  refine ⟨hIwf, ?_⟩
  have hSev := congrArg (evalNumFieldElem F) hSeq
  rw [evalNumFieldElem_normalise, evalNumFieldElem_add, evalNumFieldElem_mul, hM0] at hSev
  have hInvEqS : evalNumFieldElem F Inv = evalNumFieldElem F S := by grind
  have hBez := congrArg (evalNumFieldElem F) hxgcd.2.2.2
  rw [evalNumFieldElem_add, evalNumFieldElem_mul, evalNumFieldElem_mul,
      evalNumFieldElem_one, hM0] at hBez
  rw [hInvEqS]
  grind

/-! ## 3. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 nfp_add_wf
#assert_std3 nfp_sub_wf
#assert_std3 nfp_neg_wf
#assert_std3 nfp_mul_deg1_wf
#assert_std3 nfp_rem_sound
#assert_std3 nfp_mul_rem_sound
#assert_std3 nfp_monic_len1_eq_one
#assert_std3 nfp_eval_zero_of_dvd
#assert_std3 nfp_gcd_monic_of_right_ne
#assert_std3 nfp_gcd_full_eval_zero
#assert_std3 nfp_d5_cofactor_exact
#assert_std3 nfp_d5_cofactor_bounds
#assert_std3 nfp_d5_nonzero_of_mul_eq_minPoly
#assert_std3 nfp_d5_factor_split_eval
#assert_std3 nfp_d5_eval_pos_ne_zero
#assert_std3 nfp_d5_eval_neg_ne_zero
#assert_std3 nfp_d5_cofactor_coprime
#assert_std3 nfp_d5_factors_coprime
#assert_std3 nfp_gcd_eq_one_of_coprime
#assert_std3 nfp_xgcd_rem_inv_sound

end LeanQbe.T.Examples.BRep.Proofs
