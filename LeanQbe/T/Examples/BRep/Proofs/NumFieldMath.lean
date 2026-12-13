/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Spec.NumField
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
# Pure Number-Field Polynomial Evaluation Algebra (`BRep/Proofs/NumFieldMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) algebraic bridge connecting `BRep.Ref.evalRatPolyCReal` /
`evalNumFieldElem` to FLINT's verified `qPolyAdd` / `qPolySub` / `qPolyNeg` / `qPolyMul` /
`qPolyDivremSpec` / `qPolyInvmodSpec` and `evalZPolyC` for all `8` operations in
`BRep/Src/NumField.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Evaluation Homomorphisms (`evalRatPolyCReal` ↔ `evalQPolyReal` ↔ `evalQPolyComplex`) -/

private theorem evalRatPolyCReal_eq_evalQPolyReal (p : FmpqPoly) (x : CReal) :
    evalRatPolyCReal p x = evalQPolyReal p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalRatPolyCReal, evalQPolyReal, evalRealPoly, List.map_cons] at ih ⊢
    rw [ih]

private theorem evalQPolyComplex_ofReal_fst (p : FmpqPoly) (x : CReal) :
    (evalQPolyComplex p (x, (0 : CReal))).1 = evalRatPolyCReal p x := by
  rw [evalRatPolyCReal_eq_evalQPolyReal]
  have h := congrArg Prod.fst (evalQPolyComplex_ofReal p x)
  simpa [CComplex.ofReal] using h

public theorem evalNumFieldElem_nil (F : NumFieldRef) :
    evalNumFieldElem F [] = (0 : CReal) := rfl

public theorem evalNumFieldElem_singleton (F : NumFieldRef) (c : Rat) :
    evalNumFieldElem F [c] = CReal.ofRat c := by
  simp only [evalNumFieldElem, evalRatPolyCReal]
  grind

public theorem evalNumFieldElem_one (F : NumFieldRef) :
    evalNumFieldElem F qPolyOne = (1 : CReal) := by
  unfold evalNumFieldElem qPolyOne evalRatPolyCReal
  change CReal.ofRat 1 + F.theta * (0 : CReal) = (1 : CReal)
  have h1 : CReal.ofRat 1 = (1 : CReal) := rfl
  rw [h1]; grind

public theorem evalNumFieldElem_normalise (F : NumFieldRef) (p : FmpqPoly) :
    evalNumFieldElem F (qPolyNormalise p) = evalNumFieldElem F p := by
  unfold evalNumFieldElem
  rw [evalRatPolyCReal_eq_evalQPolyReal, evalRatPolyCReal_eq_evalQPolyReal]
  exact evalQPolyReal_normalise p F.theta

public theorem evalNumFieldElem_add (F : NumFieldRef) (A B : FmpqPoly) :
    evalNumFieldElem F (qPolyAdd A B) = evalNumFieldElem F A + evalNumFieldElem F B := by
  unfold evalNumFieldElem
  rw [← evalQPolyComplex_ofReal_fst, ← evalQPolyComplex_ofReal_fst, ← evalQPolyComplex_ofReal_fst]
  rw [evalQPolyComplex_add]
  rfl

public theorem evalNumFieldElem_neg (F : NumFieldRef) (A : FmpqPoly) :
    evalNumFieldElem F (qPolyNeg A) = -evalNumFieldElem F A := by
  unfold evalNumFieldElem
  rw [← evalQPolyComplex_ofReal_fst, ← evalQPolyComplex_ofReal_fst]
  rw [evalQPolyComplex_neg]
  rfl

public theorem evalNumFieldElem_sub (F : NumFieldRef) (A B : FmpqPoly) :
    evalNumFieldElem F (qPolySub A B) = evalNumFieldElem F A - evalNumFieldElem F B := by
  unfold evalNumFieldElem
  rw [← evalQPolyComplex_ofReal_fst, ← evalQPolyComplex_ofReal_fst, ← evalQPolyComplex_ofReal_fst]
  rw [evalQPolyComplex_sub]
  rfl

public theorem evalNumFieldElem_mul (F : NumFieldRef) (A B : FmpqPoly) :
    evalNumFieldElem F (qPolyMul A B) = evalNumFieldElem F A * evalNumFieldElem F B := by
  unfold evalNumFieldElem
  have h1 := evalQPolyComplex_ofReal A F.theta
  have h2 := evalQPolyComplex_ofReal B F.theta
  have h3 := evalQPolyComplex_ofReal (qPolyMul A B) F.theta
  have hm := evalQPolyComplex_mul A B (CComplex.ofReal F.theta)
  rw [h1, h2, h3] at hm
  have hfst := congrArg Prod.fst hm
  simp only [CComplex.ofReal, cMul_eq] at hfst
  have hmul : CComplex.cMul (evalQPolyReal A F.theta, (0 : CReal))
        (evalQPolyReal B F.theta, (0 : CReal)) =
      (evalQPolyReal A F.theta * evalQPolyReal B F.theta, (0 : CReal)) := by
    unfold CComplex.cMul; congr 1 <;> grind
  change (evalQPolyReal (qPolyMul A B) F.theta) =
      (CComplex.cMul (evalQPolyReal A F.theta, (0 : CReal))
        (evalQPolyReal B F.theta, (0 : CReal))).1 at hfst
  rw [hmul] at hfst
  rw [evalRatPolyCReal_eq_evalQPolyReal, evalRatPolyCReal_eq_evalQPolyReal,
    evalRatPolyCReal_eq_evalQPolyReal]
  exact hfst

/-! ## 2. Exact Zero / Equality & Ring Closure Under `NumFieldIrred` -/

public theorem nf_eval_eq_zero_iff {F : NumFieldRef} {A : FmpqPoly}
    (hF : NumFieldIrred F) (hA : NumFieldElemWf F A) :
    evalNumFieldElem F A = (0 : CReal) ↔ A = [] := by
  constructor
  · intro hev
    by_cases hnil : A = []
    · exact hnil
    · exact absurd hev (hF.2.2.2 A hA.1 hnil hA.2)
  · rintro rfl; rfl

public theorem nf_add_wf {F : NumFieldRef} {A B : FmpqPoly}
    (hA : NumFieldElemWf F A) (hB : NumFieldElemWf F B) :
    NumFieldElemWf F (qPolyAdd A B) := by
  refine ⟨qPolyIsNormal_add A B, ?_⟩
  have hlen := qPolyAdd_length_le A B
  have := hA.2; have := hB.2
  omega

public theorem nf_sub_wf {F : NumFieldRef} {A B : FmpqPoly}
    (hA : NumFieldElemWf F A) (hB : NumFieldElemWf F B) :
    NumFieldElemWf F (qPolySub A B) := by
  refine ⟨qPolyIsNormal_sub A B, ?_⟩
  have hlen := qPolySub_length_le A B
  have := hA.2; have := hB.2
  omega

public theorem nf_neg_wf {F : NumFieldRef} {A : FmpqPoly}
    (hA : NumFieldElemWf F A) :
    NumFieldElemWf F (qPolyNeg A) := by
  refine ⟨qPolyIsNormal_neg A, ?_⟩
  unfold qPolyNeg
  have hlen := qPolyNormalise_length_le (A.map (- ·))
  simp only [List.length_map] at hlen
  have := hA.2
  omega

private theorem qPolySub_eq_nil_iff {A B : FmpqPoly}
    (hA : qPolyIsNormal A) (hB : qPolyIsNormal B) :
    qPolySub A B = [] ↔ A = B := by
  constructor
  · intro h0
    apply qPoly_eq_of_normal_evalC hA hB
    intro z
    have hsub := evalQPolyComplex_sub A B z
    rw [h0, evalQPolyComplex_nil] at hsub
    change (0 : CComplex) = evalQPolyComplex A z - evalQPolyComplex B z at hsub
    grind
  · rintro rfl
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_sub A A) qPolyIsNormal_nil
    intro z
    rw [evalQPolyComplex_sub, evalQPolyComplex_nil]
    change evalQPolyComplex A z - evalQPolyComplex A z = 0
    grind

public theorem nf_eval_eq_iff {F : NumFieldRef} {A B : FmpqPoly}
    (hF : NumFieldIrred F) (hA : NumFieldElemWf F A) (hB : NumFieldElemWf F B) :
    evalNumFieldElem F A = evalNumFieldElem F B ↔ A = B := by
  constructor
  · intro heq
    have hDwf : NumFieldElemWf F (qPolySub A B) := nf_sub_wf hA hB
    have hDev : evalNumFieldElem F (qPolySub A B) = (0 : CReal) := by
      rw [evalNumFieldElem_sub, heq]; grind
    have hDnil : qPolySub A B = [] := (nf_eval_eq_zero_iff hF hDwf).mp hDev
    exact (qPolySub_eq_nil_iff hA.1 hB.1).mp hDnil
  · rintro rfl; rfl

public theorem nf_mul_deg1_wf {F : NumFieldRef} {A B : FmpqPoly}
    (_hF : NumFieldIrred F) (hdeg : F.minPoly.length ≤ 2)
    (hA : NumFieldElemWf F A) (hB : NumFieldElemWf F B) :
    NumFieldElemWf F (qPolyMul A B) := by
  refine ⟨qPolyIsNormal_mul A B, ?_⟩
  have hle := qPolyMul_length_le A B hA.1 hB.1
  have := hA.2; have := hB.2
  split at hle <;> omega

public theorem nf_mul_rem_sound {F : NumFieldRef} {A B Qp Rp : FmpqPoly}
    (hF : NumFieldIrred F) (hdiv : qPolyDivremSpec Qp Rp (qPolyMul A B) F.minPoly) :
    NumFieldElemWf F Rp ∧
    evalNumFieldElem F Rp = evalNumFieldElem F A * evalNumFieldElem F B := by
  rcases hdiv with ⟨_, _, hRnorm, hRlen, hEq⟩
  have hMnorm : qPolyNormalise F.minPoly = F.minPoly := hF.1.1.symm
  have hMge2 : 2 ≤ F.minPoly.length := hF.2.1
  rw [hMnorm] at hRlen hEq
  have hRwf : NumFieldElemWf F Rp := ⟨hRnorm, by
    rcases hRlen with rfl | hlt
    · simp; omega
    · exact hlt⟩
  refine ⟨hRwf, ?_⟩
  have hev := congrArg (evalNumFieldElem F) hEq
  rw [evalNumFieldElem_normalise, evalNumFieldElem_mul, evalNumFieldElem_add,
    evalNumFieldElem_mul] at hev
  have hM0 : evalNumFieldElem F F.minPoly = (0 : CReal) := hF.2.2.1
  rw [hM0] at hev
  grind

public theorem nf_invmod_sound {F : NumFieldRef} {A Inv : FmpqPoly}
    (hF : NumFieldIrred F) (hinv : qPolyInvmodSpec Inv A F.minPoly) :
    NumFieldElemWf F Inv ∧
    evalNumFieldElem F A * evalNumFieldElem F Inv = (1 : CReal) := by
  rcases hinv with ⟨_, hInorm, hIlen, hcase⟩
  have hMnorm : qPolyNormalise F.minPoly = F.minPoly := hF.1.1.symm
  have hMge2 : 2 ≤ F.minPoly.length := hF.2.1
  rw [hMnorm] at hIlen hcase
  have hIwf : NumFieldElemWf F Inv := ⟨hInorm, by
    rcases hIlen with rfl | hlt
    · simp; omega
    · exact hlt⟩
  refine ⟨hIwf, ?_⟩
  rcases hcase with ⟨h1, _⟩ | ⟨_, q, hEq⟩
  · omega
  · have hev := congrArg (evalNumFieldElem F) hEq
    rw [evalNumFieldElem_mul, evalNumFieldElem_add, evalNumFieldElem_mul,
      evalNumFieldElem_one] at hev
    have hM0 : evalNumFieldElem F F.minPoly = (0 : CReal) := hF.2.2.1
    rw [hM0] at hev
    grind

/-! ## 3. Exact Sign Bridges for `brep_nf_sgn` (`len = 0, 1, ≥ 2`) -/

public theorem nf_evalZPolyC_ofZPoly (F : NumFieldRef) (cs : FmpzPoly) (den : Nat)
    (hden : 0 < den) :
    (evalZPolyC cs (F.theta, (0 : CReal))).1 =
      CReal.ofRat (den : Rat) * evalNumFieldElem F (qPolyOfZPoly cs den) := by
  have h1 := evalQPolyComplex_ofZPoly cs den (CComplex.ofReal F.theta)
  have h2 := evalQPolyComplex_ofReal (qPolyOfZPoly cs den) F.theta
  have h3 := evalZPolyComplex_ofReal cs F.theta
  have h4 := evalZPolyC_eq_evalZPolyComplex cs (CComplex.ofReal F.theta)
  have hfst : evalQPolyReal (qPolyOfZPoly cs den) F.theta =
      CReal.ofRat ((1 : Rat) / ((den : Int) : Rat)) * evalZPolyReal cs F.theta := by
    rw [h2, h3] at h1
    have hf := congrArg Prod.fst h1
    change evalQPolyReal (qPolyOfZPoly cs den) F.theta =
      (CComplex.ofRat ((1 : Rat) / ((den : Int) : Rat)) *
        CComplex.ofReal (evalZPolyReal cs F.theta)).1 at hf
    have hmul : CComplex.ofRat ((1 : Rat) / ((den : Int) : Rat)) *
        CComplex.ofReal (evalZPolyReal cs F.theta) =
        CComplex.ofReal (CReal.ofRat ((1 : Rat) / ((den : Int) : Rat)) *
          evalZPolyReal cs F.theta) := by
      unfold CComplex.ofRat CComplex.ofReal
      change CComplex.cMul _ _ = _
      unfold CComplex.cMul; congr 1 <;> grind
    rw [hmul] at hf
    exact hf
  have hdenR : ((den : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (by omega)
  have hcan : CReal.ofRat (den : Rat) *
      CReal.ofRat ((1 : Rat) / ((den : Int) : Rat)) = (1 : CReal) := by
    rw [← CReal.ofRat_mul]
    have hq : (den : Rat) * ((1 : Rat) / ((den : Int) : Rat)) = 1 := by
      rw [← rat_intCast_natCast den]; grind
    rw [hq]; rfl
  have hzfst : (evalZPolyC cs (F.theta, (0 : CReal))).1 = evalZPolyReal cs F.theta := by
    have := congrArg Prod.fst (h4.trans h3)
    simpa [CComplex.ofReal] using this
  rw [hzfst]
  unfold evalNumFieldElem
  rw [evalRatPolyCReal_eq_evalQPolyReal, hfst]
  calc evalZPolyReal cs F.theta
      = (1 : CReal) * evalZPolyReal cs F.theta := by grind
    _ = (CReal.ofRat (den : Rat) * CReal.ofRat ((1 : Rat) / ((den : Int) : Rat))) *
          evalZPolyReal cs F.theta := by rw [hcan]
    _ = CReal.ofRat (den : Rat) *
          (CReal.ofRat ((1 : Rat) / ((den : Int) : Rat)) * evalZPolyReal cs F.theta) := by grind

public theorem nf_sgn_of_pos_num {F : NumFieldRef} {cs : FmpzPoly} {den : Nat}
    (hden : 0 < den) (hpos : (0 : CReal) < (evalZPolyC cs (F.theta, (0 : CReal))).1) :
    (0 : CReal) < evalNumFieldElem F (qPolyOfZPoly cs den) := by
  rw [nf_evalZPolyC_ofZPoly F cs den hden] at hpos
  have hdpos : (0 : CReal) < CReal.ofRat (den : Rat) :=
    (CReal.ofRat_lt_iff 0 (den : Rat)).mpr (Rat.natCast_pos.mpr hden)
  have hinv : (0 : CReal) < (CReal.ofRat (den : Rat))⁻¹ :=
    (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := CReal.ofRat (den : Rat))).mpr hdpos
  have hm := CReal.mul_lt_mul_of_pos_left hpos hinv
  have hne : CReal.ofRat (den : Rat) ≠ 0 := hdpos.2.symm
  have hcan : (CReal.ofRat (den : Rat))⁻¹ * CReal.ofRat (den : Rat) = 1 := by
    rw [CReal.mul_comm, CReal.mul_inv_cancel hne]
  have h0 : (CReal.ofRat (den : Rat))⁻¹ * (0 : CReal) = 0 := by grind
  rw [h0, ← CReal.mul_assoc, hcan, CReal.one_mul] at hm
  exact hm

public theorem nf_sgn_of_neg_num {F : NumFieldRef} {cs : FmpzPoly} {den : Nat}
    (hden : 0 < den) (hneg : (evalZPolyC cs (F.theta, (0 : CReal))).1 < (0 : CReal)) :
    evalNumFieldElem F (qPolyOfZPoly cs den) < (0 : CReal) := by
  rw [nf_evalZPolyC_ofZPoly F cs den hden] at hneg
  have hdpos : (0 : CReal) < CReal.ofRat (den : Rat) :=
    (CReal.ofRat_lt_iff 0 (den : Rat)).mpr (Rat.natCast_pos.mpr hden)
  have hinv : (0 : CReal) < (CReal.ofRat (den : Rat))⁻¹ :=
    (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := CReal.ofRat (den : Rat))).mpr hdpos
  have hm := CReal.mul_lt_mul_of_pos_left hneg hinv
  have hne : CReal.ofRat (den : Rat) ≠ 0 := hdpos.2.symm
  have hcan : (CReal.ofRat (den : Rat))⁻¹ * CReal.ofRat (den : Rat) = 1 := by
    rw [CReal.mul_comm, CReal.mul_inv_cancel hne]
  have h0 : (CReal.ofRat (den : Rat))⁻¹ * (0 : CReal) = 0 := by grind
  rw [h0, ← CReal.mul_assoc, hcan, CReal.one_mul] at hm
  exact hm

public theorem nf_sgn_const_of_int {F : NumFieldRef} {c0 : Int} {den : Nat}
    (hden : 0 < den) (hc0 : c0 ≠ 0) :
    (c0 < 0 → evalNumFieldElem F (qPolyOfZPoly [c0] den) < (0 : CReal)) ∧
    (¬ c0 < 0 → (0 : CReal) < evalNumFieldElem F (qPolyOfZPoly [c0] den)) := by
  have hnorm : zPolyIsNormal [c0] := by simp [zPolyIsNormal, zPolyNormalise, hc0]
  have hq : qPolyOfZPoly [c0] den = [(c0 : Rat) / ((den : Nat) : Rat)] := by
    rw [qPolyOfZPoly_eq_map hnorm hden]; rfl
  rw [hq, evalNumFieldElem_singleton]
  have hdpos : (0 : Rat) < ((den : Nat) : Rat) := Rat.natCast_pos.mpr hden
  constructor
  · intro hlt
    have hcR : (c0 : Rat) < (0 : Rat) := by
      have : ((c0 : Int) : Rat) < ((0 : Int) : Rat) := Rat.intCast_lt_intCast.mpr hlt
      exact this
    have hdiv : (c0 : Rat) / ((den : Nat) : Rat) < (0 : Rat) := by
      rw [Rat.div_def]
      have hpos : (0 : Rat) < (-(c0 : Rat)) * ((den : Nat) : Rat)⁻¹ :=
        Rat.mul_pos (by grind) (Rat.inv_pos.mpr hdpos)
      grind
    exact (CReal.ofRat_lt_iff _ 0).mpr hdiv
  · intro hge
    have hgt : (0 : Int) < c0 := by omega
    have hcR : (0 : Rat) < (c0 : Rat) := by
      have : ((0 : Int) : Rat) < ((c0 : Int) : Rat) := Rat.intCast_lt_intCast.mpr hgt
      exact this
    have hdiv : (0 : Rat) < (c0 : Rat) / ((den : Nat) : Rat) := by
      rw [Rat.div_def]
      exact Rat.mul_pos hcR (Rat.inv_pos.mpr hdpos)
    exact (CReal.ofRat_lt_iff 0 _).mpr hdiv

public theorem nf_sgn_tri_zero {x : CReal} (h : x = (0 : CReal)) :
    (0#64 = 0#64 ↔ x = (0 : CReal)) ∧
    (0#64 = 1#64 ↔ (0 : CReal) < x) ∧
    (0#64 = BitVec.ofInt 64 (-1) ↔ x < (0 : CReal)) := by
  subst h
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩,
    ⟨fun h0 => absurd h0 (by decide), fun hlt => absurd hlt (by grind)⟩,
    ⟨fun h0 => absurd h0 (by decide), fun hlt => absurd hlt (by grind)⟩⟩

public theorem nf_sgn_tri_pos {x : CReal} (h : (0 : CReal) < x) :
    (1#64 = 0#64 ↔ x = (0 : CReal)) ∧
    (1#64 = 1#64 ↔ (0 : CReal) < x) ∧
    (1#64 = BitVec.ofInt 64 (-1) ↔ x < (0 : CReal)) := by
  refine ⟨⟨fun h0 => absurd h0 (by decide), fun heq => by subst heq; exact absurd h (by grind)⟩,
    ⟨fun _ => h, fun _ => rfl⟩,
    ⟨fun h0 => absurd h0 (by decide), fun hlt => by grind⟩⟩

public theorem nf_sgn_tri_neg {x : CReal} (h : x < (0 : CReal)) :
    (BitVec.ofInt 64 (-1) = 0#64 ↔ x = (0 : CReal)) ∧
    (BitVec.ofInt 64 (-1) = 1#64 ↔ (0 : CReal) < x) ∧
    (BitVec.ofInt 64 (-1) = BitVec.ofInt 64 (-1) ↔ x < (0 : CReal)) := by
  refine ⟨⟨fun h0 => absurd h0 (by decide), fun heq => by subst heq; exact absurd h (by grind)⟩,
    ⟨fun h0 => absurd h0 (by decide), fun hgt => by grind⟩,
    ⟨fun _ => h, fun _ => rfl⟩⟩

/-! ## 4. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 evalNumFieldElem_nil
#assert_std3 evalNumFieldElem_singleton
#assert_std3 evalNumFieldElem_one
#assert_std3 evalNumFieldElem_normalise
#assert_std3 evalNumFieldElem_add
#assert_std3 evalNumFieldElem_neg
#assert_std3 evalNumFieldElem_sub
#assert_std3 evalNumFieldElem_mul
#assert_std3 nf_eval_eq_zero_iff
#assert_std3 nf_eval_eq_iff
#assert_std3 nf_add_wf
#assert_std3 nf_sub_wf
#assert_std3 nf_neg_wf
#assert_std3 nf_mul_deg1_wf
#assert_std3 nf_mul_rem_sound
#assert_std3 nf_invmod_sound
#assert_std3 nf_evalZPolyC_ofZPoly
#assert_std3 nf_sgn_of_pos_num
#assert_std3 nf_sgn_of_neg_num
#assert_std3 nf_sgn_const_of_int
#assert_std3 nf_sgn_tri_zero
#assert_std3 nf_sgn_tri_pos
#assert_std3 nf_sgn_tri_neg

end LeanQbe.T.Examples.BRep.Proofs
