/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RurCert
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Query.Spec.RurCheck
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Examples.BRep.Proofs.NumFieldMath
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
# Pure RUR Algebra, D5 Splitting, & `RurCert` Bridge (`BRep/Query/Proofs/RurCheckMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `[M4]`-clean, `#assert_std3` on every exported theorem)
algebraic bridge connecting `BRep/Query/Spec/RurCheck.lean` to FLINT's verified polynomial theory
and `Flint/Proofs/RurCert.lean`:
1. Exact rational comparison, `fmpq_poly` rational evaluation, and IVT sign-change algebra.
2. Squarefree D5 dynamic-splitting cofactor/sign lemmas over `RurFieldModel`.
3. Modular polynomial arithmetic (`mul`, `pow`, `scale`, `add`, `composeExps`, `composePoly`)
   preserving `qPolyDivremSpec` modulo `M`.
4. Exact structural isomorphism to `Flint/Proofs/RurCert.lean` (`RurMPoly`, `composePoly`,
   `IsRurBracket`, `SatisfiesSemiAlg`) invoking `rur_check_root_sound_rem` directly.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Query.Spec

/-! ## 1. Rational Comparison, `fmpq_poly` Rational Evaluation, & IVT Sign Algebra -/

/-- Project `RurFieldModel` to `NumFieldRef` to reuse `NumFieldMath` lemmas. -/
@[expose] public def rurFieldToNumFieldRef (F : RurFieldModel) : NumFieldRef :=
  ⟨F.minPoly, F.theta⟩

public theorem rur_evalRatPolyCReal_eq_evalQPolyReal (p : FmpqPoly) (x : CReal) :
    evalRatPolyCReal p x = evalQPolyReal p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalRatPolyCReal, evalQPolyReal, evalRealPoly, List.map_cons] at ih ⊢
    rw [ih]

public theorem rur_bigRat_toRat_eq (q : BigRat) :
    q.toRat = (q.num : Rat) / ((q.den : Nat) : Rat) := by
  have h1 : q.toRat = Rat.divInt q.num (q.den : Int) := by
    rw [Rat.divInt_ofNat, ← Rat.normalize_eq_mkRat (Nat.ne_of_gt q.den_pos)]
    exact (Rat.normalize_eq_mk' q.num q.den (Nat.ne_of_gt q.den_pos) q.reduced).symm
  rw [h1, Rat.divInt_eq_div, Rat.intCast_natCast]

public theorem rur_br_cmp_lt {qa qb : BigRat}
    (h : qa.num * (qb.den : Int) < qb.num * (qa.den : Int)) : qa.toRat < qb.toRat :=
  (BigRat.toRat_lt_iff qa qb).mp h

public theorem rur_br_cmp_eq {qa qb : BigRat}
    (h : qa.num * (qb.den : Int) = qb.num * (qa.den : Int)) : qa.toRat = qb.toRat :=
  congrArg BigRat.toRat (BigRat.eq_of_cross_eq h)

public theorem rur_bi_denotes_zero_iff {st : PoolState} {h : BitVec 64} {z : Int}
    (hden : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro heq
    subst heq
    rcases hden with ⟨_, henc⟩ | ⟨_, _, heven, _⟩
    · unfold encodeInline at henc
      have h1 : (BitVec.ofInt 64 (2 * z + 1)).toInt = (1#64 : BitVec 64).toInt :=
        congrArg BitVec.toInt henc.symm
      have hbd : -(2 ^ 63 : Int) ≤ 2 * z + 1 ∧ 2 * z + 1 < 2 ^ 63 := by
        rcases ‹isInlineInt z› with ⟨hlo, hhi⟩; omega
      have hti : (BitVec.ofInt 64 (2 * z + 1)).toInt = 2 * z + 1 := by
        rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [hti] at h1
      have h1v : (1#64 : BitVec 64).toInt = 1 := by decide
      rw [h1v] at h1
      omega
    · exfalso; exact absurd heven (by decide)
  · rintro rfl
    rcases hden with ⟨_, henc⟩ | ⟨hni, _⟩
    · rw [henc]; decide
    · exfalso; apply hni; constructor <;> omega

private theorem rat_natCast_ne_zero {n : Nat} (hn : 0 < n) : ((n : Nat) : Rat) ≠ 0 := by
  have hpos : (0 : Rat) < ((n : Nat) : Rat) := Rat.natCast_pos.mpr hn
  grind

public theorem rur_bigRat_num_zero_iff (q : BigRat) : q.num = 0 ↔ q.toRat = 0 := by
  rw [rur_bigRat_toRat_eq]
  have hd : ((q.den : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero q.den_pos
  constructor
  · intro h0; rw [h0]; simp only [Rat.intCast_zero]; grind
  · intro h0
    have h1 : (q.num : Rat) = 0 := by grind
    exact Rat.intCast_inj.mp (by simpa using h1)

public theorem rur_bigRat_num_neg_iff (q : BigRat) : q.num < 0 ↔ q.toRat < 0 := by
  rw [rur_bigRat_toRat_eq]
  have hd : (0 : Rat) < ((q.den : Nat) : Rat) := Rat.natCast_pos.mpr q.den_pos
  have hinv : (0 : Rat) < ((q.den : Nat) : Rat)⁻¹ := Rat.inv_pos.mpr hd
  constructor
  · intro hlt
    have hq : (q.num : Rat) < 0 := by
      have := Rat.intCast_lt_intCast.mpr hlt; simpa using this
    rw [Rat.div_def]
    have hpos : (0 : Rat) < (-(q.num : Rat)) * ((q.den : Nat) : Rat)⁻¹ :=
      Rat.mul_pos (by grind) hinv
    grind
  · intro hlt
    apply Classical.byContradiction
    intro hge
    have hnn : (0 : Int) ≤ q.num := by omega
    have hq : (0 : Rat) ≤ (q.num : Rat) := by
      have := Rat.intCast_le_intCast.mpr hnn; simpa using this
    rw [Rat.div_def] at hlt
    have hres : (0 : Rat) ≤ (q.num : Rat) * ((q.den : Nat) : Rat)⁻¹ :=
      Rat.mul_nonneg hq (Rat.le_of_lt hinv)
    grind

public theorem rur_rat_mul_neg_of_opp_sign {a b : Rat}
    (ha : a ≠ 0) (hb : b ≠ 0) (hopp : (a < 0) ≠ (b < 0)) : a * b < 0 := by
  by_cases haNeg : a < 0
  · have hbPos : 0 < b := by
      have hnb : ¬ b < 0 := fun h => hopp (propext ⟨fun _ => h, fun _ => haNeg⟩)
      grind
    have hpos : 0 < (-a) * b := Rat.mul_pos (by grind) hbPos
    grind
  · have haPos : 0 < a := by grind
    have hbNeg : b < 0 := by
      apply Classical.byContradiction
      intro hnb
      exact hopp (propext ⟨fun h => absurd h haNeg, fun h => absurd h hnb⟩)
    have hpos : 0 < a * (-b) := Rat.mul_pos haPos (by grind)
    grind

public theorem rur_evalQPoly_normalise (p : FmpqPoly) (x : Rat) :
    evalQPoly (qPolyNormalise p) x = evalQPoly p x := by
  have h := evalQPolyReal_normalise p (CReal.ofRat x)
  rw [evalQPolyReal_ofRat, evalQPolyReal_ofRat] at h
  exact CReal.ofRat_inj.mp h

public theorem rur_evalQPoly_ofZPoly (cs : FmpzPoly) (den : Nat) (hden : 0 < den) (x : Rat) :
    evalQPoly (qPolyOfZPoly cs den) x = evalZPoly cs x / ((den : Nat) : Rat) := by
  have hd : ((den : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero hden
  unfold qPolyOfZPoly
  rw [rur_evalQPoly_normalise]
  induction cs with
  | nil => simp only [List.map_nil, evalQPoly, evalZPoly]; grind
  | cons c rest ih =>
    simp only [List.map_cons, evalQPoly, evalZPoly, ih]
    grind

public theorem rur_mkNorm_evalQPoly (cs : FmpzPoly) (den : Nat) (hden : 0 < den) (x : Rat)
    (v : BigRat) (hv : v.toRat = evalZPoly cs x)
    (hdz : (v.den : Int) * (den : Int) ≠ 0) :
    (BigRat.mkNorm v.num ((v.den : Int) * (den : Int)) hdz).toRat =
      evalQPoly (qPolyOfZPoly cs den) x := by
  rw [BigRat.toRat_mkNorm, Rat.divInt_eq_div, rur_evalQPoly_ofZPoly cs den hden x, ← hv,
    rur_bigRat_toRat_eq v]
  have hv0 : ((v.den : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero v.den_pos
  have hd0 : ((den : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero hden
  simp only [Rat.intCast_mul, Rat.intCast_natCast]
  grind

/-! ## 2. D5 Dynamic-Splitting & Sign Evaluation Algebra Over `RurFieldModel` -/

private theorem rur_creal_mul_eq_zero_left {a b : CReal} (hm : a * b = 0) (hb : b ≠ 0) :
    a = 0 := by
  have h1 := congrArg (· * b⁻¹) hm
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hb, CReal.mul_one] at h1
  have h0 : (0 : CReal) * b⁻¹ = 0 := by grind
  exact h1.trans h0

private theorem rur_creal_mul_eq_zero_right {a b : CReal} (hm : a * b = 0) (ha : a ≠ 0) :
    b = 0 := by
  rw [CReal.mul_comm] at hm
  exact rur_creal_mul_eq_zero_left hm ha

public theorem rur_rem_eval_eq {F : RurFieldModel} {A Qp Rp : FmpqPoly}
    (hF : RurFieldAlgebraWf F) (hdiv : qPolyDivremSpec Qp Rp A F.minPoly) :
    qPolyIsNormal Rp ∧ evalRatPolyCReal Rp F.theta = evalRatPolyCReal A F.theta := by
  rcases hdiv with ⟨_, _, hRnorm, _, hEq⟩
  have hMnorm : qPolyNormalise F.minPoly = F.minPoly := hF.1.1.symm
  rw [hMnorm] at hEq
  refine ⟨hRnorm, ?_⟩
  let Fr := rurFieldToNumFieldRef F
  have hev := congrArg (evalNumFieldElem Fr) hEq
  rw [evalNumFieldElem_normalise, evalNumFieldElem_add, evalNumFieldElem_mul] at hev
  have hM0 : evalNumFieldElem Fr F.minPoly = (0 : CReal) := hF.2.2.2.2
  rw [hM0] at hev
  change evalNumFieldElem Fr Rp = evalNumFieldElem Fr A
  grind

public theorem rur_eval_zero_of_dvd {F : RurFieldModel} {G A : FmpqPoly}
    (hdvd : qPolyDivides G A) (hG0 : evalRatPolyCReal G F.theta = (0 : CReal)) :
    evalRatPolyCReal A F.theta = (0 : CReal) := by
  rcases hdvd with ⟨u, hu⟩
  let Fr := rurFieldToNumFieldRef F
  have hev := congrArg (evalNumFieldElem Fr) hu
  rw [evalNumFieldElem_normalise, evalNumFieldElem_mul] at hev
  change evalNumFieldElem Fr G = (0 : CReal) at hG0
  rw [hG0] at hev
  change evalNumFieldElem Fr A = (0 : CReal)
  grind

public theorem rur_gcd_monic_of_right_ne {G A M : FmpqPoly}
    (hMne : qPolyNormalise M ≠ []) (hgcd : qPolyIsGcd G A M) : qPolyIsMonic G := by
  rcases hgcd.2.1 with ⟨_, hM0, _⟩ | hmonic
  · exact absurd hM0 hMne
  · exact hmonic

public theorem rur_gcd_full_eval_zero {F : RurFieldModel} {G A : FmpqPoly}
    (hF : RurFieldAlgebraWf F) (hgcd : qPolyIsGcd G A F.minPoly)
    (hGe : F.minPoly.length ≤ G.length) :
    evalRatPolyCReal A F.theta = (0 : CReal) := by
  have hMnorm : qPolyIsNormal F.minPoly := hF.1.1
  have hMne : F.minPoly ≠ [] := hF.1.2.1
  have hGmon : qPolyIsMonic G := rur_gcd_monic_of_right_ne (by rwa [← hMnorm]) hgcd
  rcases hgcd.2.2.2.1 with ⟨u, hu⟩
  rw [← hMnorm] at hu
  let u' := qPolyNormalise u
  have huEq : F.minPoly = qPolyMul u' G := by
    rw [hu]
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
    intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_normalise]
  have hu'Ne : u' ≠ [] := by
    intro h0; rw [h0] at huEq; exact hMne huEq
  have hlen : F.minPoly.length = u'.length + G.length - 1 := by
    rw [huEq]; exact qPolyMul_length_eq (qPolyIsNormal_normalise u) hGmon.1 hu'Ne hGmon.2.1
  have hu'Pos : 1 ≤ u'.length := by
    cases h : u' with | nil => exact absurd h hu'Ne | cons _ _ => simp
  have hu'Len1 : u'.length = 1 := by omega
  have hG0 : evalRatPolyCReal G F.theta = (0 : CReal) := by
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
        let Fr := rurFieldToNumFieldRef F
        have hev := congrArg (evalNumFieldElem Fr) huEq
        rw [evalNumFieldElem_mul, evalNumFieldElem_singleton] at hev
        have hM0 : evalNumFieldElem Fr F.minPoly = (0 : CReal) := hF.2.2.2.2
        rw [hM0] at hev
        have hcR : CReal.ofRat c ≠ (0 : CReal) := by
          intro h0
          by_cases hlt : c < 0
          · have h1 : CReal.ofRat c < (0 : CReal) := (CReal.ofRat_lt_iff c 0).mpr hlt
            rw [h0] at h1; grind
          · have hgt : (0 : Rat) < c := by grind
            have h1 : (0 : CReal) < CReal.ofRat c := (CReal.ofRat_lt_iff 0 c).mpr hgt
            rw [h0] at h1; grind
        exact rur_creal_mul_eq_zero_right hev.symm hcR
  exact rur_eval_zero_of_dvd hgcd.2.2.1 hG0

public theorem rur_d5_cofactor_exact {M G Qp Rp : FmpqPoly}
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

public theorem rur_d5_nonzero_of_mul_eq_minPoly {F : RurFieldModel} {G Qp : FmpqPoly}
    (hF : RurFieldAlgebraWf F) (hEq : qPolyMul Qp G = F.minPoly) :
    G ≠ [] ∧ Qp ≠ [] := by
  have hMne : F.minPoly ≠ [] := hF.1.2.1
  constructor
  · intro h0
    have hnil : qPolyMul Qp [] = [] := by
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
      intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_nil]; simp only [cMul_eq]; grind
    rw [h0, hnil] at hEq; exact hMne hEq.symm
  · intro h0; rw [h0] at hEq; exact hMne hEq.symm

public theorem rur_d5_factor_split_eval {F : RurFieldModel} {G Qp : FmpqPoly}
    (hF : RurFieldAlgebraWf F) (hEq : qPolyMul Qp G = F.minPoly) :
    (evalRatPolyCReal G F.theta ≠ (0 : CReal) → evalRatPolyCReal Qp F.theta = (0 : CReal)) ∧
    (evalRatPolyCReal Qp F.theta ≠ (0 : CReal) → evalRatPolyCReal G F.theta = (0 : CReal)) := by
  let Fr := rurFieldToNumFieldRef F
  have hm : evalNumFieldElem Fr Qp * evalNumFieldElem Fr G = (0 : CReal) := by
    rw [← evalNumFieldElem_mul, hEq]
    exact hF.2.2.2.2
  exact ⟨fun hGne => rur_creal_mul_eq_zero_left hm hGne,
         fun hQne => rur_creal_mul_eq_zero_right hm hQne⟩

public theorem rur_sgn_of_pos_num {F : RurFieldModel} {cs : FmpzPoly} {den : Nat}
    (hden : 0 < den) (hpos : (0 : CReal) < (evalZPolyC cs (F.theta, (0 : CReal))).1) :
    (0 : CReal) < evalRatPolyCReal (qPolyOfZPoly cs den) F.theta :=
  nf_sgn_of_pos_num (F := rurFieldToNumFieldRef F) hden hpos

public theorem rur_sgn_of_neg_num {F : RurFieldModel} {cs : FmpzPoly} {den : Nat}
    (hden : 0 < den) (hneg : (evalZPolyC cs (F.theta, (0 : CReal))).1 < (0 : CReal)) :
    evalRatPolyCReal (qPolyOfZPoly cs den) F.theta < (0 : CReal) :=
  nf_sgn_of_neg_num (F := rurFieldToNumFieldRef F) hden hneg

public theorem rur_d5_eval_pos_ne_zero {F : RurFieldModel} {cs : FmpzPoly} {den : Nat}
    (hden : 0 < den) (hpos : (0 : CReal) < (evalZPolyC cs (F.theta, (0 : CReal))).1) :
    evalRatPolyCReal (qPolyOfZPoly cs den) F.theta ≠ (0 : CReal) := by
  have h := rur_sgn_of_pos_num (F := F) hden hpos
  intro h0; rw [h0] at h; grind

public theorem rur_d5_eval_neg_ne_zero {F : RurFieldModel} {cs : FmpzPoly} {den : Nat}
    (hden : 0 < den) (hneg : (evalZPolyC cs (F.theta, (0 : CReal))).1 < (0 : CReal)) :
    evalRatPolyCReal (qPolyOfZPoly cs den) F.theta ≠ (0 : CReal) := by
  have h := rur_sgn_of_neg_num (F := F) hden hneg
  intro h0; rw [h0] at h; grind

public theorem rur_sgn_const_of_int {F : RurFieldModel} {c0 : Int} {den : Nat}
    (hden : 0 < den) (hc0 : c0 ≠ 0) :
    (c0 < 0 → evalRatPolyCReal (qPolyOfZPoly [c0] den) F.theta < (0 : CReal)) ∧
    (¬ c0 < 0 → (0 : CReal) < evalRatPolyCReal (qPolyOfZPoly [c0] den) F.theta) :=
  nf_sgn_const_of_int (F := rurFieldToNumFieldRef F) hden hc0

public theorem rur_sgn_tri_zero {x : CReal} (h : x = (0 : CReal)) :
    (0#64 = 0#64 ↔ x = (0 : CReal)) ∧
    (0#64 = 1#64 ↔ (0 : CReal) < x) ∧
    (0#64 = BitVec.ofInt 64 (-1) ↔ x < (0 : CReal)) :=
  nf_sgn_tri_zero h

public theorem rur_sgn_tri_pos {x : CReal} (h : (0 : CReal) < x) :
    (1#64 = 0#64 ↔ x = (0 : CReal)) ∧
    (1#64 = 1#64 ↔ (0 : CReal) < x) ∧
    (1#64 = BitVec.ofInt 64 (-1) ↔ x < (0 : CReal)) :=
  nf_sgn_tri_pos h

public theorem rur_sgn_tri_neg {x : CReal} (h : x < (0 : CReal)) :
    (BitVec.ofInt 64 (-1) = 0#64 ↔ x = (0 : CReal)) ∧
    (BitVec.ofInt 64 (-1) = 1#64 ↔ (0 : CReal) < x) ∧
    (BitVec.ofInt 64 (-1) = BitVec.ofInt 64 (-1) ↔ x < (0 : CReal)) :=
  nf_sgn_tri_neg h

/-! ## 3. Modular Univariate & Multivariate Composition Algebra -/

public theorem rur_divrem_zero {M : FmpqPoly} (hM : qPolyIsNormal M) (hGe : 2 ≤ M.length) :
    qPolyDivremSpec [] qPolyZero qPolyZero M := by
  have hMne : qPolyNormalise M ≠ [] := by
    rw [← hM]; intro h0; rw [h0] at hGe; simp at hGe
  exact ⟨hMne, qPolyIsNormal_nil, qPolyIsNormal_nil, Or.inl rfl, rfl⟩

public theorem rur_divrem_one {M : FmpqPoly} (hM : qPolyIsNormal M) (hGe : 2 ≤ M.length) :
    qPolyDivremSpec [] qPolyOne qPolyOne M := by
  have hMne : qPolyNormalise M ≠ [] := by
    rw [← hM]; intro h0; rw [h0] at hGe; simp at hGe
  refine ⟨hMne, qPolyIsNormal_nil, qPolyIsNormal_one, Or.inr (by rw [← hM]; simp [qPolyOne]; omega),
    ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_add _ _)
  intro z
  rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_mul,
    evalQPolyComplex_nil]
  simp only [cAdd_eq, cMul_eq]; grind

public theorem rur_divrem_mul_step {M A B R1 R2 R3 Q1 Q2 Q3 : FmpqPoly}
    (h1 : qPolyDivremSpec Q1 R1 A M)
    (h2 : qPolyDivremSpec Q2 R2 B M)
    (h3 : qPolyDivremSpec Q3 R3 (qPolyMul R1 R2) M) :
    ∃ Q : FmpqPoly, qPolyDivremSpec Q R3 (qPolyMul A B) M := by
  rcases h1 with ⟨hMne, _, _, _, hEq1⟩
  rcases h2 with ⟨_, _, _, _, hEq2⟩
  rcases h3 with ⟨_, _, hR3n, hR3l, hEq3⟩
  let Q := qPolyAdd (qPolyAdd (qPolyMul Q1 (qPolyMul Q2 M))
    (qPolyAdd (qPolyMul Q1 R2) (qPolyMul R1 Q2))) Q3
  refine ⟨Q, hMne, qPolyIsNormal_add _ _, hR3n, hR3l, ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_add _ _)
  intro z
  have hz1 := congrArg (fun p => evalQPolyComplex p z) hEq1
  have hz2 := congrArg (fun p => evalQPolyComplex p z) hEq2
  have hz3 := congrArg (fun p => evalQPolyComplex p z) hEq3
  rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_mul,
    evalQPolyComplex_normalise] at hz1 hz2
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_add,
    evalQPolyComplex_mul, evalQPolyComplex_normalise] at hz3
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_add,
    evalQPolyComplex_mul, evalQPolyComplex_normalise]
  simp only [Q, evalQPolyComplex_add, evalQPolyComplex_mul]
  rw [hz1, hz2]
  simp only [cAdd_eq, cMul_eq] at hz3 ⊢
  grind

public theorem rur_divrem_mul_right {M A B R1 R3 Q1 Q3 : FmpqPoly}
    (h1 : qPolyDivremSpec Q1 R1 A M)
    (h3 : qPolyDivremSpec Q3 R3 (qPolyMul R1 B) M) :
    ∃ Q : FmpqPoly, qPolyDivremSpec Q R3 (qPolyMul A B) M := by
  rcases h1 with ⟨hMne, _, _, _, hEq1⟩
  rcases h3 with ⟨_, _, hR3n, hR3l, hEq3⟩
  let Q := qPolyAdd (qPolyMul Q1 B) Q3
  refine ⟨Q, hMne, qPolyIsNormal_add _ _, hR3n, hR3l, ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_add _ _)
  intro z
  have hz1 := congrArg (fun p => evalQPolyComplex p z) hEq1
  have hz3 := congrArg (fun p => evalQPolyComplex p z) hEq3
  rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_mul,
    evalQPolyComplex_normalise] at hz1
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_add,
    evalQPolyComplex_mul, evalQPolyComplex_normalise] at hz3
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_add,
    evalQPolyComplex_mul, evalQPolyComplex_normalise]
  simp only [Q, evalQPolyComplex_add, evalQPolyComplex_mul]
  rw [hz1]
  simp only [cAdd_eq, cMul_eq] at hz3 ⊢
  grind

public theorem rur_divrem_pow_succ {M Base R1 R2 Q1 Q2 : FmpqPoly} {k : Nat}
    (h1 : qPolyDivremSpec Q1 R1 (rurPolyPow Base k) M)
    (h2 : qPolyDivremSpec Q2 R2 (qPolyMul R1 Base) M) :
    ∃ Q : FmpqPoly, qPolyDivremSpec Q R2 (rurPolyPow Base (k + 1)) M := by
  obtain ⟨Q, hQ⟩ := rur_divrem_mul_right h1 h2
  rcases hQ with ⟨hMne, hQn, hRn, hRl, hEq⟩
  refine ⟨Q, hMne, hQn, hRn, hRl, ?_⟩
  rw [← hEq]
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_normalise _)
  intro z
  simp only [rurPolyPow, evalQPolyComplex_normalise, evalQPolyComplex_mul, cMul_eq]
  grind

private theorem qPolyScale_length_le (c : Rat) (p : FmpqPoly) :
    (qPolyScale c p).length ≤ p.length := by
  unfold qPolyScale
  have h := qPolyNormalise_length_le (p.map fun x => c * x)
  simpa [List.length_map] using h

private theorem evalQPolyComplex_scale (c : Rat) (p : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyScale c p) z = CComplex.ofRat c * evalQPolyComplex p z := by
  unfold qPolyScale
  rw [evalQPolyComplex_normalise]
  induction p with
  | nil =>
    simp only [List.map_nil, evalQPolyComplex]
    change (0, 0) = CComplex.cMul (CComplex.ofRat c) (0, 0)
    unfold CComplex.cMul CComplex.ofRat
    congr 1 <;> grind
  | cons a as ih =>
    simp only [List.map_cons, evalQPolyComplex, evalComplexPoly]
    change CComplex.cAdd (CComplex.ofRat (c * a))
      (CComplex.cMul z (evalQPolyComplex (as.map fun x => c * x) z)) =
      CComplex.ofRat c * CComplex.cAdd (CComplex.ofRat a)
        (CComplex.cMul z (evalQPolyComplex as z))
    rw [ih]
    have hmul : CComplex.ofRat (c * a) = CComplex.ofRat c * CComplex.ofRat a := by
      unfold CComplex.ofRat
      change (_, _) = CComplex.cMul _ _
      unfold CComplex.cMul
      congr 1
      · rw [CReal.ofRat_mul]; grind
      · grind
    rw [hmul]
    simp only [cAdd_eq, cMul_eq]; grind

public theorem rur_divrem_scale {M A R1 Q1 : FmpqPoly} (c : Rat)
    (h1 : qPolyDivremSpec Q1 R1 A M) :
    ∃ Q : FmpqPoly, qPolyDivremSpec Q (qPolyScale c R1) (qPolyScale c A) M := by
  rcases h1 with ⟨hMne, _, _, hR1l, hEq1⟩
  refine ⟨qPolyScale c Q1, hMne, qPolyIsNormal_normalise _, qPolyIsNormal_normalise _, ?_, ?_⟩
  · rcases hR1l with rfl | hlt
    · left; rfl
    · right; exact Nat.lt_of_le_of_lt (qPolyScale_length_le c R1) hlt
  · apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_add _ _)
    intro z
    have hz1 := congrArg (fun p => evalQPolyComplex p z) hEq1
    rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_mul,
      evalQPolyComplex_normalise] at hz1
    rw [evalQPolyComplex_normalise, evalQPolyComplex_scale, evalQPolyComplex_add,
      evalQPolyComplex_mul, evalQPolyComplex_scale, evalQPolyComplex_scale,
      evalQPolyComplex_normalise, hz1]
    simp only [cAdd_eq, cMul_eq]; grind

public theorem rur_divrem_add {M A B R1 R2 Q1 Q2 : FmpqPoly}
    (hM : qPolyIsNormal M) (hGe : 2 ≤ M.length)
    (h1 : qPolyDivremSpec Q1 R1 A M)
    (h2 : qPolyDivremSpec Q2 R2 B M) :
    ∃ Q : FmpqPoly, qPolyDivremSpec Q (qPolyAdd R1 R2) (qPolyAdd A B) M := by
  rcases h1 with ⟨hMne, _, _, hR1l, hEq1⟩
  rcases h2 with ⟨_, _, _, hR2l, hEq2⟩
  refine ⟨qPolyAdd Q1 Q2, hMne, qPolyIsNormal_add _ _, qPolyIsNormal_add _ _, ?_, ?_⟩
  · right
    have hle := qPolyAdd_length_le R1 R2
    have h1lt : R1.length < (qPolyNormalise M).length := by
      rcases hR1l with rfl | hlt
      · rw [← hM]; simp; omega
      · exact hlt
    have h2lt : R2.length < (qPolyNormalise M).length := by
      rcases hR2l with rfl | hlt
      · rw [← hM]; simp; omega
      · exact hlt
    omega
  · apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_add _ _)
    intro z
    have hz1 := congrArg (fun p => evalQPolyComplex p z) hEq1
    have hz2 := congrArg (fun p => evalQPolyComplex p z) hEq2
    rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_mul,
      evalQPolyComplex_normalise] at hz1 hz2
    rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_add,
      evalQPolyComplex_mul, evalQPolyComplex_add, evalQPolyComplex_add,
      evalQPolyComplex_normalise, hz1, hz2]
    simp only [cAdd_eq, cMul_eq]; grind

public theorem rur_divrem_of_norm_eq {M A B R Q : FmpqPoly}
    (heq : qPolyNormalise A = qPolyNormalise B)
    (hdiv : qPolyDivremSpec Q R A M) : qPolyDivremSpec Q R B M := by
  rcases hdiv with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4, heq.symm.trans h5⟩

public theorem rur_composeExps_snoc (es : List RurVarPowModel) (vp : RurVarPowModel)
    (h : List FmpqPoly) :
    qPolyNormalise (rurComposeExps (es ++ [vp]) h) =
      qPolyNormalise (qPolyMul (rurComposeExps es h)
        (rurPolyPow (h.getD vp.varIdx qPolyZero) vp.exp)) := by
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_normalise _)
  intro z
  rw [evalQPolyComplex_normalise, evalQPolyComplex_normalise, evalQPolyComplex_mul]
  induction es with
  | nil =>
    simp only [List.nil_append, rurComposeExps, evalQPolyComplex_mul]
    have h1 : evalQPolyComplex qPolyOne z = ((1 : CReal), (0 : CReal)) := by
      simp only [qPolyOne, evalQPolyComplex, evalComplexPoly, List.map_cons, List.map_nil,
        CComplex.ofRat]
      have h1r : CReal.ofRat 1 = (1 : CReal) := rfl
      rw [h1r]
      change CComplex.cAdd (1, 0) (CComplex.cMul z (0, 0)) = (1, 0)
      unfold CComplex.cAdd CComplex.cMul
      congr 1 <;> grind
    rw [h1]; simp only [cMul_eq]
    change _ * (1, 0) = (1, 0) * _
    have h1c : ((1 : CReal), (0 : CReal)) = (1 : CComplex) := rfl
    rw [h1c]; grind
  | cons a rest ih =>
    simp only [List.cons_append, rurComposeExps, evalQPolyComplex_mul, ih, cMul_eq]
    grind

public theorem rur_composePoly_snoc (ts : RurPolyModel) (t : RurTermModel)
    (h : List FmpqPoly) :
    qPolyNormalise (rurComposePoly (ts ++ [t]) h) =
      qPolyNormalise (qPolyAdd (rurComposePoly ts h) (rurComposeTerm t h)) := by
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_normalise _)
  intro z
  rw [evalQPolyComplex_normalise, evalQPolyComplex_normalise, evalQPolyComplex_add]
  induction ts with
  | nil =>
    simp only [List.nil_append, rurComposePoly, qPolyZero, evalQPolyComplex_add,
      evalQPolyComplex_nil, cAdd_eq]
    grind
  | cons a rest ih =>
    simp only [List.cons_append, rurComposePoly, evalQPolyComplex_add, ih, cAdd_eq]
    grind

/-! ## 4. Direct Bridge to `Flint.Proofs.RurCert` (`rur_check_root_sound_rem`) -/

/-- Convert a bounds-checked `RurVarPowModel` to `Fin n × Nat`. -/
@[expose] public def rurVarPowToFin (n : Nat) (vp : RurVarPowModel) (h : vp.varIdx < n) :
    Fin n × Nat :=
  (⟨vp.varIdx, h⟩, vp.exp)

/-- Convert a bounds-checked exponent list to `List (Fin n × Nat)`. -/
@[expose] public def rurExpsToFin (n : Nat) :
    (es : List RurVarPowModel) → (∀ vp ∈ es, vp.varIdx < n) → List (Fin n × Nat)
  | [], _ => []
  | vp :: rest, h =>
    rurVarPowToFin n vp (h vp (List.Mem.head _)) ::
      rurExpsToFin n rest (fun x hx => h x (List.Mem.tail _ hx))

/-- Convert a bounds-checked `RurTermModel` to `Flint.Proofs.RurTerm n`. -/
@[expose] public def rurTermToRurCert (n : Nat) (t : RurTermModel) (h : rurTermVarsOk n t) :
    RurTerm n :=
  ⟨t.coeff, rurExpsToFin n t.exps h⟩

/-- Convert a bounds-checked `RurPolyModel` to `Flint.Proofs.RurMPoly n`. -/
@[expose] public def rurPolyToRurCert (n : Nat) :
    (p : RurPolyModel) → rurPolyVarsOk n p → RurMPoly n
  | [], _ => []
  | t :: ts, h =>
    rurTermToRurCert n t (h t (List.Mem.head _)) ::
      rurPolyToRurCert n ts (fun x hx => h x (List.Mem.tail _ hx))

/-- Convert `kind : Nat` (`0=GT, 1=GE, 2=NE`) to `Flint.Proofs.RurIneqKind`. -/
@[expose] public def rurKindToRurCert : Nat → RurIneqKind
  | 0 => .gt
  | 1 => .ge
  | _ => .ne

/-- Convert a bounds-checked `RurIneqModel` to `Flint.Proofs.RurIneq n`. -/
@[expose] public def rurIneqToRurCert (n : Nat) (iq : RurIneqModel)
    (h : rurPolyVarsOk n iq.poly) : RurIneq n :=
  ⟨rurPolyToRurCert n iq.poly h, rurKindToRurCert iq.kind⟩

/-- Convert a coordinate polynomial list to `Fin coords.length → FmpqPoly`. -/
@[expose] public def rurCoordsToFn (coords : List FmpqPoly) : Fin coords.length → FmpqPoly :=
  fun i => coords.getD i.val qPolyZero

public theorem rurCRealPow_eq_pow (x : CReal) (k : Nat) :
    rurCRealPow x k = CReal.pow x k := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [rurCRealPow, CReal.pow, ih]

public theorem rurPolyPow_eq_qPolyPow (p : FmpqPoly) (k : Nat) :
    rurPolyPow p k = qPolyPow p k := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [rurPolyPow, qPolyPow, ih]

public theorem rurComposePoly_eq_composePoly (coords : List FmpqPoly)
    (p : RurPolyModel) (hp : rurPolyVarsOk coords.length p) :
    rurComposePoly p coords =
      composePoly (rurPolyToRurCert coords.length p hp) (rurCoordsToFn coords) := by
  have hexps : ∀ (es : List RurVarPowModel) (hes : ∀ vp ∈ es, vp.varIdx < coords.length),
      rurComposeExps es coords =
        composeExps (rurExpsToFin coords.length es hes) (rurCoordsToFn coords) := by
    intro es
    induction es with
    | nil => intro _; rfl
    | cons vp rest ih =>
      intro hes
      simp only [rurComposeExps, rurExpsToFin, rurVarPowToFin, composeExps, rurCoordsToFn,
        rurPolyPow_eq_qPolyPow]
      rw [ih (fun x hx => hes x (List.Mem.tail _ hx))]
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [rurComposePoly, rurComposeTerm, rurPolyToRurCert, rurTermToRurCert, composePoly]
    rw [hexps t.exps (hp t (List.Mem.head _)), ih (fun x hx => hp x (List.Mem.tail _ hx))]

public theorem rurMpolyEval_eq_mpolyEval (coords : List FmpqPoly)
    (p : RurPolyModel) (hp : rurPolyVarsOk coords.length p) (θ : CReal) :
    rurMpolyEval p (fun i => evalRatPolyCReal (coords.getD i qPolyZero) θ) =
      mpolyEval (rurPolyToRurCert coords.length p hp)
        (fun i => evalQPolyReal (rurCoordsToFn coords i) θ) := by
  have hexps : ∀ (es : List RurVarPowModel) (hes : ∀ vp ∈ es, vp.varIdx < coords.length),
      rurEvalExps es (fun i => evalRatPolyCReal (coords.getD i qPolyZero) θ) =
        evalExps (rurExpsToFin coords.length es hes)
          (fun i => evalQPolyReal (rurCoordsToFn coords i) θ) := by
    intro es
    induction es with
    | nil => intro _; rfl
    | cons vp rest ih =>
      intro hes
      simp only [rurEvalExps, rurExpsToFin, rurVarPowToFin, evalExps, rurCRealPow_eq_pow]
      rw [rur_evalRatPolyCReal_eq_evalQPolyReal, ih (fun x hx => hes x (List.Mem.tail _ hx))]
      rfl
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [rurMpolyEval, rurPolyToRurCert, rurTermToRurCert, mpolyEval]
    rw [hexps t.exps (hp t (List.Mem.head _)), ih (fun x hx => hp x (List.Mem.tail _ hx))]

public theorem rurIneqKindHolds_iff (kind : Nat) (v : CReal) :
    rurIneqKindHolds kind v ↔
      (kind = 0 ∨ kind = 1 ∨ kind = 2) ∧ (rurKindToRurCert kind).holds v := by
  unfold rurIneqKindHolds
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨Or.inl rfl, h⟩
    · exact ⟨Or.inr (Or.inl rfl), h⟩
    · exact ⟨Or.inr (Or.inr rfl), h⟩
  · rintro ⟨rfl | rfl | rfl, h⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · exact Or.inr (Or.inr ⟨rfl, h⟩)

public theorem rurIneqKindHolds_of_sgn {kind : Nat} {sgn : BitVec 64} {v : CReal}
    (htri : (sgn = 0#64 ↔ v = (0 : CReal)) ∧
            (sgn = 1#64 ↔ (0 : CReal) < v) ∧
            (sgn = BitVec.ofInt 64 (-1) ↔ v < (0 : CReal)))
    (hchk : (kind = 0 ∧ sgn = 1#64) ∨
            (kind = 1 ∧ (sgn = 0#64 ∨ sgn = 1#64)) ∨
            (kind = 2 ∧ sgn ≠ 0#64)) :
    rurIneqKindHolds kind v := by
  rcases hchk with ⟨rfl, h1⟩ | ⟨rfl, h0 | h1⟩ | ⟨rfl, hne⟩
  · exact Or.inl ⟨rfl, htri.2.1.mp h1⟩
  · exact Or.inr (Or.inl ⟨rfl, by rw [htri.1.mp h0]; exact CReal.le_refl 0⟩)
  · exact Or.inr (Or.inl ⟨rfl, (htri.2.1.mp h1).1⟩)
  · exact Or.inr (Or.inr ⟨rfl, fun h0 => hne (htri.1.mpr h0)⟩)

/-- Convert a bounds-checked equation list to `List (RurMPoly n)`. -/
@[expose] public def rurEqsToRurCert (n : Nat) :
    (eqs : List RurPolyModel) → (∀ f ∈ eqs, rurPolyVarsOk n f) → List (RurMPoly n)
  | [], _ => []
  | f :: rest, h =>
    rurPolyToRurCert n f (h f (List.Mem.head _)) ::
      rurEqsToRurCert n rest (fun g hg => h g (List.Mem.tail _ hg))

/-- Convert a bounds-checked inequality list to `List (RurIneq n)`. -/
@[expose] public def rurIneqsToRurCert (n : Nat) :
    (ineqs : List RurIneqModel) → (∀ iq ∈ ineqs, rurPolyVarsOk n iq.poly) → List (RurIneq n)
  | [], _ => []
  | iq :: rest, h =>
    rurIneqToRurCert n iq (h iq (List.Mem.head _)) ::
      rurIneqsToRurCert n rest (fun j hj => h j (List.Mem.tail _ hj))

private theorem mem_rurEqsToRurCert_iff {n : Nat} :
    ∀ (eqs : List RurPolyModel) (heqs : ∀ f ∈ eqs, rurPolyVarsOk n f) (g : RurMPoly n),
      g ∈ rurEqsToRurCert n eqs heqs ↔
        ∃ (f : RurPolyModel) (hf : f ∈ eqs), g = rurPolyToRurCert n f (heqs f hf)
  | [], _, _ => by simp [rurEqsToRurCert]
  | f :: rest, heqs, g => by
    simp only [rurEqsToRurCert, List.mem_cons]
    rw [mem_rurEqsToRurCert_iff rest (fun x hx => heqs x (List.Mem.tail _ hx)) g]
    constructor
    · rintro (rfl | ⟨f', hf', rfl⟩)
      · exact ⟨f, Or.inl rfl, rfl⟩
      · exact ⟨f', Or.inr hf', rfl⟩
    · rintro ⟨f', hf', rfl⟩
      rcases hf' with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr ⟨f', hrest, rfl⟩

private theorem mem_rurIneqsToRurCert_iff {n : Nat} :
    ∀ (ineqs : List RurIneqModel) (hiqs : ∀ iq ∈ ineqs, rurPolyVarsOk n iq.poly) (g : RurIneq n),
      g ∈ rurIneqsToRurCert n ineqs hiqs ↔
        ∃ (iq : RurIneqModel) (hiq : iq ∈ ineqs), g = rurIneqToRurCert n iq (hiqs iq hiq)
  | [], _, _ => by simp [rurIneqsToRurCert]
  | iq :: rest, hiqs, g => by
    simp only [rurIneqsToRurCert, List.mem_cons]
    rw [mem_rurIneqsToRurCert_iff rest (fun x hx => hiqs x (List.Mem.tail _ hx)) g]
    constructor
    · rintro (rfl | ⟨iq', hiq', rfl⟩)
      · exact ⟨iq, Or.inl rfl, rfl⟩
      · exact ⟨iq', Or.inr hiq', rfl⟩
    · rintro ⟨iq', hiq', rfl⟩
      rcases hiq' with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr ⟨iq', hrest, rfl⟩

/-- **Master RUR Bridge Theorem (`rur_check_root_sound_from_checks`)**:
Composes the runtime checks of `brep_rur_check_ivt`, `brep_rur_check_eqs`, and
`brep_rur_check_ineqs` directly with `Flint.Proofs.rur_check_root_sound_rem` to yield
`RurSatisfiesSemiAlg` over `CReal`! -/
public theorem rur_check_root_sound_from_checks
    {F : RurFieldModel} {eqs : List RurPolyModel} {ineqs : List RurIneqModel}
    {coords : List FmpqPoly}
    (hIso : RurFieldIsolates F)
    (hBr : RurBracketOk F.minPoly F.lo F.hi)
    (hEqs : ∀ fj ∈ eqs, rurPolyVarsOk coords.length fj ∧
      ∃ q : FmpqPoly, qPolyDivremSpec q [] (rurComposePoly fj coords) F.minPoly)
    (hIneqs : ∀ iq ∈ ineqs, rurPolyVarsOk coords.length iq.poly ∧
      ∃ q r : FmpqPoly,
        qPolyDivremSpec q r (rurComposePoly iq.poly coords) F.minPoly ∧
        rurIneqKindHolds iq.kind (evalRatPolyCReal r F.theta)) :
    ∃ θ : CReal,
      CReal.ofRat F.lo ≤ θ ∧ θ ≤ CReal.ofRat F.hi ∧
      evalRatPolyCReal F.minPoly θ = (0 : CReal) ∧
      RurSatisfiesSemiAlg eqs ineqs
        (fun i => evalRatPolyCReal (coords.getD i qPolyZero) θ) := by
  have hEqVars : ∀ fj ∈ eqs, rurPolyVarsOk coords.length fj := fun fj hfj => (hEqs fj hfj).1
  have hIqVars : ∀ iq ∈ ineqs, rurPolyVarsOk coords.length iq.poly :=
    fun iq hiq => (hIneqs iq hiq).1
  let Fcert := rurEqsToRurCert coords.length eqs hEqVars
  let Qcert := rurIneqsToRurCert coords.length ineqs hIqVars
  have hIsBr : IsRurBracket F.minPoly F.lo F.hi := hBr
  have hCertEqs : ∀ Fj ∈ Fcert, ∃ q : FmpqPoly,
      qPolyDivremSpec q [] (composePoly Fj (rurCoordsToFn coords)) F.minPoly := by
    intro Fj hFj
    obtain ⟨fj, hfj, hEq⟩ := (mem_rurEqsToRurCert_iff eqs hEqVars Fj).mp hFj
    rw [hEq, ← rurComposePoly_eq_composePoly coords fj (hEqVars fj hfj)]
    exact (hEqs fj hfj).2
  have hCertIneqs : ∀ iq ∈ Qcert, ∃ q r : FmpqPoly,
      qPolyDivremSpec q r (composePoly iq.poly (rurCoordsToFn coords)) F.minPoly ∧
      ∀ θ : CReal, CReal.ofRat F.lo ≤ θ → θ ≤ CReal.ofRat F.hi →
        evalQPolyReal F.minPoly θ = 0 → iq.kind.holds (evalQPolyReal r θ) := by
    intro iqC hiqC
    obtain ⟨iq, hiq, hEq⟩ := (mem_rurIneqsToRurCert_iff ineqs hIqVars iqC).mp hiqC
    obtain ⟨q, r, hdiv, hholds⟩ := (hIneqs iq hiq).2
    refine ⟨q, r, ?_, ?_⟩
    · rw [hEq]
      dsimp only [rurIneqToRurCert]
      rw [← rurComposePoly_eq_composePoly coords iq.poly (hIqVars iq hiq)]
      exact hdiv
    · intro θ hlo hhi hM
      have hM' : evalRatPolyCReal F.minPoly θ = 0 := by
        rwa [rur_evalRatPolyCReal_eq_evalQPolyReal]
      have hθ : θ = F.theta := hIso θ hlo hhi hM'
      subst hθ
      rw [hEq]
      dsimp only [rurIneqToRurCert]
      rw [← rur_evalRatPolyCReal_eq_evalQPolyReal]
      exact ((rurIneqKindHolds_iff iq.kind _).mp hholds).2
  obtain ⟨θ, hlo, hhi, hM, hV, hS⟩ :=
    rur_check_root_sound_rem Fcert Qcert F.minPoly (rurCoordsToFn coords) F.lo F.hi
      hIsBr hCertEqs hCertIneqs
  have hM' : evalRatPolyCReal F.minPoly θ = 0 := by
    rwa [rur_evalRatPolyCReal_eq_evalQPolyReal]
  refine ⟨θ, hlo, hhi, hM', ?_, ?_⟩
  · intro fj hfj
    rw [rurMpolyEval_eq_mpolyEval coords fj (hEqVars fj hfj) θ]
    exact hV (rurPolyToRurCert coords.length fj (hEqVars fj hfj))
      ((mem_rurEqsToRurCert_iff eqs hEqVars _).mpr ⟨fj, hfj, rfl⟩)
  · intro iq hiq
    rw [rurMpolyEval_eq_mpolyEval coords iq.poly (hIqVars iq hiq) θ]
    have hK := hS (rurIneqToRurCert coords.length iq (hIqVars iq hiq))
      ((mem_rurIneqsToRurCert_iff ineqs hIqVars _).mpr ⟨iq, hiq, rfl⟩)
    obtain ⟨_, _, _, hholds⟩ := (hIneqs iq hiq).2
    exact (rurIneqKindHolds_iff iq.kind _).mpr ⟨((rurIneqKindHolds_iff iq.kind _).mp hholds).1, hK⟩

/-- Direct `Flint.Proofs.SatisfiesSemiAlg` corollary over `RurMPoly` / `RurIneq` / `evalQPolyReal`
for callers consuming `RurCert.lean` types directly. -/
public theorem rur_check_root_sound_rurCert
    {F : RurFieldModel} {eqs : List RurPolyModel} {ineqs : List RurIneqModel}
    {coords : List FmpqPoly}
    (hIso : RurFieldIsolates F)
    (hBr : RurBracketOk F.minPoly F.lo F.hi)
    (hEqs : ∀ fj ∈ eqs, rurPolyVarsOk coords.length fj ∧
      ∃ q : FmpqPoly, qPolyDivremSpec q [] (rurComposePoly fj coords) F.minPoly)
    (hIneqs : ∀ iq ∈ ineqs, rurPolyVarsOk coords.length iq.poly ∧
      ∃ q r : FmpqPoly,
        qPolyDivremSpec q r (rurComposePoly iq.poly coords) F.minPoly ∧
        rurIneqKindHolds iq.kind (evalRatPolyCReal r F.theta)) :
    ∃ θ : CReal,
      CReal.ofRat F.lo ≤ θ ∧ θ ≤ CReal.ofRat F.hi ∧
      evalQPolyReal F.minPoly θ = 0 ∧
      SatisfiesSemiAlg
        (rurEqsToRurCert coords.length eqs (fun fj h => (hEqs fj h).1))
        (rurIneqsToRurCert coords.length ineqs (fun iq h => (hIneqs iq h).1))
        (fun i => evalQPolyReal (rurCoordsToFn coords i) θ) := by
  obtain ⟨θ, hlo, hhi, hM, hV, hS⟩ :=
    rur_check_root_sound_from_checks hIso hBr hEqs hIneqs
  refine ⟨θ, hlo, hhi, by rwa [← rur_evalRatPolyCReal_eq_evalQPolyReal], ?_, ?_⟩
  · intro Fj hFj
    obtain ⟨fj, hfj, hEq⟩ := (mem_rurEqsToRurCert_iff eqs _ Fj).mp hFj
    rw [hEq, ← rurMpolyEval_eq_mpolyEval coords fj (hEqs fj hfj).1 θ]
    exact hV fj hfj
  · intro iqC hiqC
    obtain ⟨iq, hiq, hEq⟩ := (mem_rurIneqsToRurCert_iff ineqs _ iqC).mp hiqC
    rw [hEq]
    dsimp only [rurIneqToRurCert]
    rw [← rurMpolyEval_eq_mpolyEval coords iq.poly (hIneqs iq hiq).1 θ]
    exact ((rurIneqKindHolds_iff iq.kind _).mp (hS iq hiq)).2

/-! ## 5. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 rur_evalRatPolyCReal_eq_evalQPolyReal
#assert_std3 rur_bigRat_toRat_eq
#assert_std3 rur_br_cmp_lt
#assert_std3 rur_br_cmp_eq
#assert_std3 rur_bi_denotes_zero_iff
#assert_std3 rur_bigRat_num_zero_iff
#assert_std3 rur_bigRat_num_neg_iff
#assert_std3 rur_rat_mul_neg_of_opp_sign
#assert_std3 rur_evalQPoly_normalise
#assert_std3 rur_evalQPoly_ofZPoly
#assert_std3 rur_mkNorm_evalQPoly
#assert_std3 rur_rem_eval_eq
#assert_std3 rur_eval_zero_of_dvd
#assert_std3 rur_gcd_monic_of_right_ne
#assert_std3 rur_gcd_full_eval_zero
#assert_std3 rur_d5_cofactor_exact
#assert_std3 rur_d5_nonzero_of_mul_eq_minPoly
#assert_std3 rur_d5_factor_split_eval
#assert_std3 rur_sgn_of_pos_num
#assert_std3 rur_sgn_of_neg_num
#assert_std3 rur_d5_eval_pos_ne_zero
#assert_std3 rur_d5_eval_neg_ne_zero
#assert_std3 rur_sgn_const_of_int
#assert_std3 rur_sgn_tri_zero
#assert_std3 rur_sgn_tri_pos
#assert_std3 rur_sgn_tri_neg
#assert_std3 rur_divrem_zero
#assert_std3 rur_divrem_one
#assert_std3 rur_divrem_mul_step
#assert_std3 rur_divrem_mul_right
#assert_std3 rur_divrem_pow_succ
#assert_std3 rur_divrem_scale
#assert_std3 rur_divrem_add
#assert_std3 rur_divrem_of_norm_eq
#assert_std3 rur_composeExps_snoc
#assert_std3 rur_composePoly_snoc
#assert_std3 rurCRealPow_eq_pow
#assert_std3 rurPolyPow_eq_qPolyPow
#assert_std3 rurComposePoly_eq_composePoly
#assert_std3 rurMpolyEval_eq_mpolyEval
#assert_std3 rurIneqKindHolds_iff
#assert_std3 rurIneqKindHolds_of_sgn
#assert_std3 rur_check_root_sound_from_checks
#assert_std3 rur_check_root_sound_rurCert

end LeanQbe.T.Examples.BRep.Query.Proofs
