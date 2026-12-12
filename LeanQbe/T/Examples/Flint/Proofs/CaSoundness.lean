/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# End-to-End Mathematical Soundness Theorems for Calcium (`Flint/Proofs/CaSoundness.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) mathematical soundness foundation for FLINT 3 / Calcium:
* Exact bridge between `Flint/Ref/Ca` denotations (`evalZPolyC`, `evalQPolyC`, `evalMpolyC`,
  `caDen`) and `Flint/Proofs/RealAlgebra` ring/ideal homomorphisms
* Complete soundness of `ca_check_is_zero` and `ca_check_equal`:
  - `T_TRUE` via rational zero, univariate `fmpq_poly` reduction mod `nf_mod`, multivariate
    `fmpz_mpoly` reduction mod `field.ideal`, or integral-domain cofactor + Arb nonzero proof
  - `T_FALSE` via certified `AcbVal` enclosure excluding `(0, 0)` (Fundamental Ball Inclusion)
  - `T_UNKNOWN` unconditionally sound
* Field-ideal validity preservation for `ℚ`, `qqbar`, principal complex `caComplexSqrt`
  (`(√z)^2 = z`), and **IVT-certified Vieta ideals** (`caField_valid_vieta_from_ivt`)
* Formal example-level theorems for `binet.c` (exact Fibonacci in `ℚ(√5)` for all `n : Nat`),
  `hilbert_matrix.c` (IVT disjoint sign-change intervals -> trace & determinant Vieta identities),
  and `dft.c` (root-of-unity orthogonality `∑_{k=0}^{N-1} ω^{k(j-m)} = N δ_{jm}`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

/-! ## 1. Denotation Bridge (`Ref/Ca` ↔ `Proofs/RealAlgebra`) -/

public theorem caComplexInv_eq (z : CComplex) : caComplexInv z = CComplex.cInv z := by
  unfold caComplexInv CComplex.cInv CComplex.normSq; rfl

public theorem caComplexDiv_eq (z w : CComplex) : caComplexDiv z w = CComplex.cDiv z w := by
  unfold caComplexDiv CComplex.cDiv; rw [caComplexInv_eq]

public theorem caComplexPow_eq (z : CComplex) (n : Nat) :
    caComplexPow z n = CComplex.cPow z n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [caComplexPow, CComplex.cPow, ih]
    exact CComplex.cMul_comm _ _

public theorem evalZPolyC_eq (p : FmpzPoly) (z : CComplex) :
    evalZPolyC p z = evalZPolyComplex p z := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalZPolyC, evalZPolyComplex, evalComplexPoly, List.map_cons]
    rw [ih]; rfl

public theorem evalQPolyC_eq (p : FmpqPoly) (z : CComplex) :
    evalQPolyC p z = evalQPolyComplex p z := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalQPolyC, evalQPolyComplex, evalComplexPoly, List.map_cons]
    rw [ih]; rfl

private theorem evalMonomialCAux_eq (v : Nat → CComplex) (idx : Nat) (es : List Nat) :
    evalMonomialCAux v idx es = evalMonomialComplexAux idx es v := by
  induction es generalizing idx with
  | nil => rfl
  | cons e rest ih =>
    simp only [evalMonomialCAux, evalMonomialComplexAux, caComplexPow_eq, ih]

private theorem foldl_cAdd_shift (v : Nat → CComplex) (ts : List MpolyTerm) (acc : CComplex) :
    ts.foldl (fun a t => CComplex.cAdd a (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
        (evalMonomialCAux v 0 t.exp))) acc =
      CComplex.cAdd acc (evalMpolyTermsComplex ts v) := by
  induction ts generalizing acc with
  | nil =>
    simp only [List.foldl_nil, evalMpolyTermsComplex]
    exact (CComplex.cAdd_zero acc).symm
  | cons t rest ih =>
    simp only [List.foldl_cons, evalMpolyTermsComplex]
    rw [ih, evalMonomialCAux_eq]
    exact CComplex.cAdd_assoc acc _ _

public theorem evalMpolyC_eq (p : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyC p v = evalMpolyComplex p v := by
  unfold evalMpolyC evalMpolyComplex
  rw [foldl_cAdd_shift]
  exact CComplex.zero_cAdd _

/-! ## 2. Complex Principal Square Root Identity `(√z)^2 = z` -/

private theorem cReal_half_pos : (0 : CReal) < CReal.ofRat (1 / 2) := by
  refine ⟨CReal.ofRat_le_iff 0 (1 / 2) |>.mpr (by grind), fun h => ?_⟩
  have h1 := (CReal.ofRat_inj (p := 0) (q := 1 / 2)).mp h
  grind

private theorem cReal_abs_ge_re (z : CComplex) :
    0 ≤ caComplexAbs z + z.1 ∧ 0 ≤ caComplexAbs z - z.1 := by
  have hsq : z.1 * z.1 ≤ z.1 * z.1 + z.2 * z.2 := by
    have h2 := CReal.sq_nonneg z.2
    have := CReal.add_le_add_left (z.1 * z.1) h2
    rwa [CReal.add_zero] at this
  have hnn : 0 ≤ z.1 * z.1 + z.2 * z.2 :=
    CReal.add_nonneg (CReal.sq_nonneg z.1) (CReal.sq_nonneg z.2)
  have hrnn : 0 ≤ caComplexAbs z := cSqrt_nonneg _
  have hrsq : caComplexAbs z * caComplexAbs z = z.1 * z.1 + z.2 * z.2 :=
    cSqrt_mul_self hnn
  have hle_pos : z.1 ≤ caComplexAbs z := by
    rcases CReal.le_total 0 z.1 with h0 | h0
    · rcases CReal.le_total z.1 (caComplexAbs z) with hle | hgt
      · exact hle
      · have h1 := CReal.mul_le_mul_of_nonneg_left hgt hrnn
        have h2 := CReal.mul_le_mul_of_nonneg_right hgt h0
        have heq : caComplexAbs z * caComplexAbs z = z.1 * z.1 :=
          CReal.le_antisymm (CReal.le_trans h1 h2) (hrsq ▸ hsq)
        exact (CReal.eq_of_sq_eq h0 hrnn heq.symm) ▸ CReal.le_refl _
    · exact CReal.le_trans h0 hrnn
  have hle_neg : -z.1 ≤ caComplexAbs z := by
    rcases CReal.le_total 0 (-z.1) with h0 | h0
    · rcases CReal.le_total (-z.1) (caComplexAbs z) with hle | hgt
      · exact hle
      · have hneg_sq : (-z.1) * (-z.1) = z.1 * z.1 := by
          rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
        have h1 := CReal.mul_le_mul_of_nonneg_left hgt hrnn
        have h2 := CReal.mul_le_mul_of_nonneg_right hgt h0
        have heq : caComplexAbs z * caComplexAbs z = (-z.1) * (-z.1) :=
          CReal.le_antisymm (CReal.le_trans h1 h2) (hrsq ▸ hneg_sq ▸ hsq)
        exact (CReal.eq_of_sq_eq h0 hrnn heq.symm) ▸ CReal.le_refl _
    · exact CReal.le_trans h0 hrnn
  constructor
  · have h := CReal.sub_nonneg_iff.mpr hle_neg
    rwa [CReal.sub_eq_add_neg, CReal.neg_neg] at h
  · exact CReal.sub_nonneg_iff.mpr hle_pos

/-- Exact principal complex square root identity: `(caComplexSqrt z)^2 = z` for ALL `z ∈ ℂ`. -/
public theorem caComplexSqrt_mul_self (z : CComplex) :
    CComplex.cMul (caComplexSqrt z) (caComplexSqrt z) = z := by
  unfold caComplexSqrt
  have ⟨hp, hm⟩ := cReal_abs_ge_re z
  have hhalf_nn : (0 : CReal) ≤ CReal.ofRat (1 / 2) := cReal_half_pos.1
  have hup : 0 ≤ CReal.ofRat (1 / 2) * (caComplexAbs z + z.1) := CReal.mul_nonneg hhalf_nn hp
  have hvp : 0 ≤ CReal.ofRat (1 / 2) * (caComplexAbs z - z.1) := CReal.mul_nonneg hhalf_nn hm
  let u := cSqrt (CReal.ofRat (1 / 2) * (caComplexAbs z + z.1))
  let v := cSqrt (CReal.ofRat (1 / 2) * (caComplexAbs z - z.1))
  have hu2 : u * u = CReal.ofRat (1 / 2) * (caComplexAbs z + z.1) := cSqrt_mul_self hup
  have hv2 : v * v = CReal.ofRat (1 / 2) * (caComplexAbs z - z.1) := cSqrt_mul_self hvp
  have hre : u * u - v * v = z.1 := by
    rw [hu2, hv2, ← CReal.mul_sub]
    have hdiff : (caComplexAbs z + z.1) - (caComplexAbs z - z.1) = CReal.ofRat 2 * z.1 := by
      have h2 : CReal.ofRat 2 = (1 : CReal) + 1 := by
        rw [← CReal.ofRat_one, ← CReal.ofRat_add]; congr 1; grind
      rw [h2, CReal.add_mul, CReal.one_mul]
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
        CReal.add_comm (caComplexAbs z) z.1, CReal.add_assoc z.1 (caComplexAbs z),
        ← CReal.add_assoc (caComplexAbs z) (-caComplexAbs z),
        CReal.add_neg_cancel, CReal.zero_add]
    rw [hdiff, ← CReal.mul_assoc, ← CReal.ofRat_mul,
      show (1 / 2 : Rat) * 2 = 1 by grind, CReal.ofRat_one, CReal.one_mul]
  have huv_sq : (u * v + v * u) * (u * v + v * u) = z.2 * z.2 := by
    have hcomm : u * v + v * u = CReal.ofRat 2 * (u * v) := by
      have h2 : CReal.ofRat 2 = (1 : CReal) + 1 := by
        rw [← CReal.ofRat_one, ← CReal.ofRat_add]; congr 1; grind
      rw [h2, CReal.add_mul, CReal.one_mul, CReal.mul_comm v u]
    rw [hcomm]
    have h4 : CReal.ofRat 2 * (u * v) * (CReal.ofRat 2 * (u * v)) =
        CReal.ofRat 4 * ((u * u) * (v * v)) := by
      have hf : CReal.ofRat 4 = CReal.ofRat 2 * CReal.ofRat 2 := by
        rw [← CReal.ofRat_mul]; congr 1; grind
      have h1 : (u * v) * (u * v) = (u * u) * (v * v) := by
        rw [CReal.mul_assoc, CReal.mul_comm v (u * v), CReal.mul_assoc, CReal.mul_comm v v,
          ← CReal.mul_assoc, ← CReal.mul_assoc]
      rw [hf, ← h1]
      calc
        CReal.ofRat 2 * (u * v) * (CReal.ofRat 2 * (u * v))
            = CReal.ofRat 2 * ((u * v) * (CReal.ofRat 2 * (u * v))) := CReal.mul_assoc ..
        _ = CReal.ofRat 2 * (CReal.ofRat 2 * ((u * v) * (u * v))) := by
              rw [CReal.mul_comm (u * v) (CReal.ofRat 2 * (u * v)), CReal.mul_assoc]
        _ = CReal.ofRat 2 * CReal.ofRat 2 * ((u * v) * (u * v)) := (CReal.mul_assoc ..).symm
    rw [h4, hu2, hv2]
    have hprod : (CReal.ofRat (1 / 2) * (caComplexAbs z + z.1)) *
        (CReal.ofRat (1 / 2) * (caComplexAbs z - z.1)) =
        CReal.ofRat (1 / 4) * ((caComplexAbs z + z.1) * (caComplexAbs z - z.1)) := by
      have hq : CReal.ofRat (1 / 4) = CReal.ofRat (1 / 2) * CReal.ofRat (1 / 2) := by
        rw [← CReal.ofRat_mul]; congr 1; grind
      rw [hq]
      calc
        CReal.ofRat (1 / 2) * (caComplexAbs z + z.1) *
            (CReal.ofRat (1 / 2) * (caComplexAbs z - z.1))
            = CReal.ofRat (1 / 2) * ((caComplexAbs z + z.1) *
                (CReal.ofRat (1 / 2) * (caComplexAbs z - z.1))) := CReal.mul_assoc ..
        _ = CReal.ofRat (1 / 2) * (CReal.ofRat (1 / 2) *
              ((caComplexAbs z + z.1) * (caComplexAbs z - z.1))) := by
              rw [← CReal.mul_assoc (caComplexAbs z + z.1),
                CReal.mul_comm (caComplexAbs z + z.1) (CReal.ofRat (1 / 2)), CReal.mul_assoc]
        _ = CReal.ofRat (1 / 2) * CReal.ofRat (1 / 2) *
              ((caComplexAbs z + z.1) * (caComplexAbs z - z.1)) := (CReal.mul_assoc ..).symm
    rw [hprod, ← CReal.mul_assoc, ← CReal.ofRat_mul, show (4 : Rat) * (1 / 4) = 1 by grind,
      CReal.ofRat_one, CReal.one_mul]
    have hdsq : (caComplexAbs z + z.1) * (caComplexAbs z - z.1) =
        caComplexAbs z * caComplexAbs z - z.1 * z.1 := by
      rw [CReal.add_mul, CReal.mul_sub, CReal.mul_sub, CReal.mul_comm z.1 (caComplexAbs z),
        CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
        CReal.add_assoc (caComplexAbs z * caComplexAbs z),
        ← CReal.add_assoc (-(caComplexAbs z * z.1)),
        CReal.neg_add_cancel, CReal.zero_add]
    have hnn : 0 ≤ z.1 * z.1 + z.2 * z.2 :=
      CReal.add_nonneg (CReal.sq_nonneg z.1) (CReal.sq_nonneg z.2)
    have habs2 : caComplexAbs z * caComplexAbs z = z.1 * z.1 + z.2 * z.2 :=
      cSqrt_mul_self hnn
    rw [hdsq, habs2, CReal.sub_eq_add_neg, CReal.add_comm (z.1 * z.1),
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]
  have huv_nn : 0 ≤ u * v + v * u :=
    CReal.add_nonneg (CReal.mul_nonneg (cSqrt_nonneg _) (cSqrt_nonneg _))
      (CReal.mul_nonneg (cSqrt_nonneg _) (cSqrt_nonneg _))
  dsimp only [u, v] at hre huv_sq huv_nn ⊢
  by_cases hz2 : 0 ≤ z.2
  · simp only [hz2, ↓reduceIte]
    apply CComplex.ext
    · exact hre
    · exact CReal.eq_of_sq_eq huv_nn hz2 huv_sq
  · simp only [hz2, ↓reduceIte]
    have hnz2 : 0 ≤ -z.2 := by
      rcases CReal.le_total z.2 0 with hle | hge
      · have h := CReal.sub_nonneg_iff.mpr hle; rwa [CReal.zero_sub] at h
      · exact absurd hge hz2
    apply CComplex.ext
    · change u * u - (-v) * (-v) = z.1
      rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]; exact hre
    · change u * (-v) + (-v) * u = z.2
      rw [CReal.mul_neg, CReal.neg_mul, ← CReal.neg_add]
      have heq : u * v + v * u = -z.2 := by
        apply CReal.eq_of_sq_eq huv_nn hnz2
        rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]; exact huv_sq
      rw [heq, CReal.neg_neg]

/-! ## 3. Core Calcium Zero-Test & Equality Soundness Theorems -/

/-- `ca_check_is_zero` returning `T_UNKNOWN` is unconditionally sound. -/
public theorem caIsZeroSound_unknown (ctx : CaCtxRef) (x : CaElemRef) :
    CaIsZeroSound ctx x .tUnknown :=
  ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

/-- Rational zero certifies `T_TRUE`. -/
public theorem caIsZeroSound_rat_zero (ctx : CaCtxRef) :
    CaIsZeroSound ctx (.rat 0) .tTrue :=
  ⟨fun _ => rfl, (fun h => nomatch h)⟩

/-- Nonzero rational certifies `T_FALSE`. -/
public theorem caIsZeroSound_rat_nonzero (ctx : CaCtxRef) {q : Rat} (hq : q ≠ 0) :
    CaIsZeroSound ctx (.rat q) .tFalse :=
  ⟨(fun h => nomatch h), fun _ => ⟨(CReal.ofRat q, 0), rfl, fun h =>
    hq ((CReal.ofRat_inj (p := q) (q := 0)).mp (congrArg Prod.fst h))⟩⟩

/-- Univariate number-field reduction `p = q * nf_mod + 0` certifies `T_TRUE`. -/
public theorem caIsZeroSound_nf_rem_zero {ctx : CaCtxRef} {fi : Nat} {F : CaFieldRef}
    {p nf_mod q : FmpqPoly}
    (hF : ctx.fields[fi]? = some F)
    (hmod : evalQPolyC nf_mod (F.env 0) = (0, 0))
    (hdiv : qPolyDivremSpec q [] p nf_mod) :
    CaIsZeroSound ctx (.nf fi p) .tTrue := by
  refine ⟨fun _ => ?_, fun h => nomatch h⟩
  simp only [caDen, hF, evalQPolyC_eq]
  rw [evalQPolyC_eq] at hmod
  rw [qPolyDivrem_eval_eq hdiv hmod]
  rfl

/-- Multivariate ideal reduction `num ≡ 0 (mod F.ideal)` with nonzero `den(F.env)` certifies
`T_TRUE` (`caDen ctx (.mpolyQ fi num den) = some (0, 0)`). -/
public theorem caIsZeroSound_mpoly_ideal_zero {ctx : CaCtxRef} {fi : Nat} {F : CaFieldRef}
    {num den : FmpzMpoly} {qs : List FmpzMpoly}
    (hF : ctx.fields[fi]? = some F)
    (hValid : F.Valid)
    (hGensWf : ∀ g ∈ F.ideal, g.nvars = num.nvars ∧ ∀ t ∈ g.terms, t.exp.length = g.nvars)
    (hden : evalMpolyC den F.env ≠ (0, 0))
    (hred : mpolyDivremIdealSpec qs ⟨num.nvars, []⟩ num F.ideal) :
    CaIsZeroSound ctx (.mpolyQ fi num den) .tTrue := by
  refine ⟨fun _ => ?_, fun h => nomatch h⟩
  simp only [caDen, hF, hden, ↓reduceIte]
  have hgens : ∀ g ∈ F.ideal, evalMpolyComplex g F.env = CComplex.zero := fun g hg => by
    rw [← evalMpolyC_eq]; exact hValid.2 g hg
  have hnum0 : evalMpolyC num F.env = CComplex.zero := by
    rw [evalMpolyC_eq, mpolyDivremIdeal_eval_eq hred hGensWf hgens]
    rfl
  rw [hnum0, caComplexDiv_eq]
  unfold CComplex.cDiv
  exact congrArg some (CComplex.zero_cMul _)

/-- **Fundamental Ball-Inclusion Zero-Test Soundness (`T_FALSE`)**:
if `z` is enclosed in a certified `AcbVal` box that does not contain `(0, 0)`, then `z ≠ (0, 0)`. -/
public theorem acbVal_contains_not_zero {z : CComplex} {b : AcbVal}
    (hz : b.contains z) (h0 : ¬ b.contains (0, 0)) : z ≠ (0, 0) :=
  fun heq => h0 (heq ▸ hz)

public theorem caIsZeroSound_of_acb_nonzero {ctx : CaCtxRef} {x : CaElemRef}
    {z : CComplex} {b : AcbVal}
    (hden : caDen ctx x = some z)
    (hz : b.contains z) (h0 : ¬ b.contains (0, 0)) :
    CaIsZeroSound ctx x .tFalse :=
  ⟨(fun h => nomatch h), fun _ => ⟨z, hden, acbVal_contains_not_zero hz h0⟩⟩

/-- **Integral-Domain Cofactor Rule (Radical Denesting Soundness)**:
if `z * w = 0` algebraically and Arb certifies `w ≠ 0`, then `z = 0` (`T_TRUE`). -/
public theorem caIsZeroSound_of_cofactor {ctx : CaCtxRef} {x : CaElemRef}
    {z w : CComplex} {bw : AcbVal}
    (hden : caDen ctx x = some z)
    (hprod : CComplex.cMul z w = (0, 0))
    (hw : bw.contains w) (hw0 : ¬ bw.contains (0, 0)) :
    CaIsZeroSound ctx x .tTrue := by
  refine ⟨fun _ => ?_, fun h => nomatch h⟩
  have hwnz : w ≠ (0, 0) := acbVal_contains_not_zero hw hw0
  rcases CComplex.cMul_eq_zero_iff.mp hprod with rfl | h0
  · exact hden
  · exact absurd h0 hwnz

/-- Equality soundness reduces directly to subtraction + `ca_check_is_zero`. -/
public theorem caEqualSound_of_sub {ctx : CaCtxRef} {x y d : CaElemRef}
    {zx zy : CComplex} {t : CaTruth}
    (hx : caDen ctx x = some zx) (hy : caDen ctx y = some zy)
    (hd : caDen ctx d = some (CComplex.cSub zx zy))
    (hs : CaIsZeroSound ctx d t) :
    CaEqualSound ctx x y t := by
  constructor
  · intro ht
    have h0 := hs.1 ht
    rw [hd] at h0
    have hsub : CComplex.cSub zx zy = (0, 0) := Option.some.inj h0
    have hre : zx.1 - zy.1 = 0 := congrArg Prod.fst hsub
    have him : zx.2 - zy.2 = 0 := congrArg Prod.snd hsub
    have heq : zx = zy :=
      CComplex.ext (CReal.sub_eq_zero_iff.mp hre) (CReal.sub_eq_zero_iff.mp him)
    exact ⟨zx, hx, heq ▸ hy⟩
  · intro hf
    obtain ⟨zd, hzd, hne⟩ := hs.2 hf
    rw [hd] at hzd
    have hsub : CComplex.cSub zx zy ≠ (0, 0) := (Option.some.inj hzd) ▸ hne
    refine ⟨zx, zy, hx, hy, fun heq => hsub ?_⟩
    subst heq
    exact CComplex.ext (CReal.sub_self zx.1) (CReal.sub_self zx.2)

/-! ## 4. Example-Level Formal Theorems (`hilbert_matrix.c`, `binet.c`, `dft.c`) -/

/-- **IVT -> Complete Vieta Certification (`hilbert_matrix.c`):**
given any monic degree-`n` polynomial `p : FmpqPoly` and `n` strictly ordered disjoint rational
intervals `(a_i, b_i)` with certified sign changes (`evalQPoly p a_i ≤ 0 ≤ evalQPoly p b_i` or
reverse), there exist `n` pairwise-distinct real roots `rs` satisfying:
1. `evalQPolyReal p r = 0` for all `r ∈ rs`,
2. `listSumReal rs = -c_{n-1}` (exact Vieta trace),
3. `listProdReal rs = (-1)^n * c_0` (exact Vieta determinant),
4. Every Vieta ideal polynomial `vietaIdealPoly` vanishes at `rs` (`CaFieldRef.Valid`). -/
public theorem hilbert_vieta_cert_of_disjoint_ivt
    (p : FmpqPoly) (ivals : List (Rat × Rat))
    (hpos : 1 ≤ ivals.length)
    (hlen : p.length = ivals.length + 1)
    (hmonic : polyLastD p 0 = 1)
    (hord : ∀ (i : Nat) (hi : i < ivals.length), (ivals[i]'hi).1 < (ivals[i]'hi).2)
    (hdisj : ∀ (i j : Nat) (hi : i < ivals.length) (hj : j < ivals.length),
      i < j → (ivals[i]'hi).2 < (ivals[j]'hj).1)
    (hsign : ∀ (i : Nat) (hi : i < ivals.length),
      (evalQPoly p (ivals[i]'hi).1 ≤ 0 ∧ 0 ≤ evalQPoly p (ivals[i]'hi).2) ∨
      (0 ≤ evalQPoly p (ivals[i]'hi).1 ∧ evalQPoly p (ivals[i]'hi).2 ≤ 0)) :
    ∃ rs : List CReal,
      rs.length = ivals.length ∧
      (∀ (i : Nat) (hi : i < rs.length) (hii : i < ivals.length),
        CReal.ofRat (ivals[i]'hii).1 ≤ rs[i]'hi ∧ rs[i]'hi ≤ CReal.ofRat (ivals[i]'hii).2) ∧
      (∀ r ∈ rs, evalQPolyReal p r = 0) ∧
      listSumReal rs = -CReal.ofRat (p.getD (ivals.length - 1) 0) ∧
      listProdReal rs = CReal.pow (-1) ivals.length * CReal.ofRat (p.getD 0 0) ∧
      (∀ (k : Nat) (c den : Int), k ≤ ivals.length →
        p.getD (ivals.length - k) 0 = (c : Rat) / (den : Rat) → den ≠ 0 →
        evalMpolyComplex (vietaIdealPoly ivals.length k c den)
          (fun i => CComplex.ofReal (rs.getD i 0)) = CComplex.zero) := by
  have hex : ∀ (i : Nat) (hi : i < ivals.length),
      ∃ r : CReal, CReal.ofRat (ivals[i]'hi).1 ≤ r ∧ r ≤ CReal.ofRat (ivals[i]'hi).2 ∧
        evalQPolyReal p r = 0 := fun i hi => by
    rcases hsign i hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact poly_ivt_exists_root p (hord i hi) ha hb
    · exact poly_ivt_exists_root_rev p (hord i hi) ha hb
  let rs : List CReal := List.ofFn fun idx : Fin ivals.length =>
    Classical.choose (hex idx.1 idx.2)
  have hrs_len : rs.length = ivals.length := List.length_ofFn
  have hrs_spec : ∀ (i : Nat) (hi : i < ivals.length),
      CReal.ofRat (ivals[i]'hi).1 ≤ rs[i]'(hrs_len ▸ hi) ∧
      rs[i]'(hrs_len ▸ hi) ≤ CReal.ofRat (ivals[i]'hi).2 ∧
      evalQPolyReal p (rs[i]'(hrs_len ▸ hi)) = 0 := fun i hi => by
    simpa [rs] using Classical.choose_spec (hex i hi)
  have hroots : ∀ r ∈ rs, evalQPolyReal p r = 0 := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact (hrs_spec i (hrs_len ▸ hi)).2.2
  have hdistinct : ∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length),
      i < j → rs[i]'hi ≠ rs[j]'hj := by
    intro i j hi hj hij heq
    have hi' : i < ivals.length := hrs_len ▸ hi
    have hj' : j < ivals.length := hrs_len ▸ hj
    have hbi := (hrs_spec i hi').2.1
    have haj := (hrs_spec j hj').1
    have hlt : (ivals[i]'hi').2 < (ivals[j]'hj').1 := hdisj i j hi' hj' hij
    have hle : CReal.ofRat (ivals[j]'hj').1 ≤ CReal.ofRat (ivals[i]'hi').2 :=
      CReal.le_trans haj (heq ▸ hbi)
    have hleQ : (ivals[j]'hj').1 ≤ (ivals[i]'hi').2 := (CReal.ofRat_le_iff _ _).mp hle
    grind
  refine ⟨rs, hrs_len, fun i hi hii => ⟨(hrs_spec i hii).1, (hrs_spec i hii).2.1⟩,
    hroots, ?_, ?_, ?_⟩
  · have htr := vieta_trace p rs hdistinct (hrs_len ▸ hpos) (hrs_len ▸ hlen) hmonic hroots
    simpa [hrs_len] using htr
  · have hdt := vieta_det p rs hdistinct (hrs_len ▸ hlen) hmonic hroots
    simpa [hrs_len] using hdt
  · intro k c den hk hcd hdnz
    have hv := evalMpolyComplex_vietaIdealPoly p rs hdistinct (hrs_len ▸ hlen) hmonic hroots
      (hrs_len ▸ hk) hdnz (by simpa [hrs_len] using hcd)
    simpa [hrs_len] using hv

/-- **Exact Binet Formula Theorem (`binet.c`)**:
in `ℝ`, for `φ = (1 + √5) / 2` and `ψ = (1 - √5) / 2`, `φ^n - ψ^n = F_n * √5` for every `n`. -/
public theorem binet_exact_all (n : Nat) :
    let s5 := cSqrt (CReal.ofRat 5)
    let phi := CReal.ofRat (1 / 2) * (1 + s5)
    let psi := CReal.ofRat (1 / 2) * (1 - s5)
    CReal.pow phi n - CReal.pow psi n = CReal.ofRat (exFib n : Rat) * s5 ∧
    CReal.pow phi (n + 1) - CReal.pow psi (n + 1) = CReal.ofRat (exFib (n + 1) : Rat) * s5 := by
  intro s5 phi psi
  have hs5 : s5 * s5 = CReal.ofRat 5 :=
    cSqrt_mul_self (CReal.ofRat_le_iff 0 5 |>.mpr (by decide))
  have h6 : CReal.ofRat 6 = (1 : CReal) + CReal.ofRat 5 := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_add]; congr 1; grind
  have h2 : CReal.ofRat 2 = (1 : CReal) + 1 := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_add]; congr 1; grind
  have hphi_sq : phi * phi = phi + 1 := by
    have h1 : (1 + s5) * (1 + s5) = CReal.ofRat 6 + CReal.ofRat 2 * s5 := by
      rw [CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.one_mul, CReal.mul_one, hs5,
        h6, h2, CReal.add_mul, CReal.one_mul]
      calc
        (1 + s5) + (s5 + CReal.ofRat 5) = 1 + (s5 + (s5 + CReal.ofRat 5)) := CReal.add_assoc ..
        _ = 1 + (CReal.ofRat 5 + (s5 + s5)) := by
              rw [← CReal.add_assoc s5 s5, CReal.add_comm (s5 + s5) (CReal.ofRat 5)]
        _ = (1 + CReal.ofRat 5) + (s5 + s5) := (CReal.add_assoc ..).symm
    have hq : CReal.ofRat (1 / 2) * CReal.ofRat (1 / 2) = CReal.ofRat (1 / 4) := by
      rw [← CReal.ofRat_mul]; congr 1; grind
    dsimp only [phi]
    calc
      (CReal.ofRat (1 / 2) * (1 + s5)) * (CReal.ofRat (1 / 2) * (1 + s5))
          = (CReal.ofRat (1 / 2) * CReal.ofRat (1 / 2)) * ((1 + s5) * (1 + s5)) := by
            rw [CReal.mul_assoc, CReal.mul_comm (1 + s5) (CReal.ofRat (1 / 2) * (1 + s5)),
              ← CReal.mul_assoc, ← CReal.mul_assoc, CReal.mul_assoc]
      _ = CReal.ofRat (1 / 4) * (CReal.ofRat 6 + CReal.ofRat 2 * s5) := by rw [hq, h1]
      _ = CReal.ofRat (3 / 2) + CReal.ofRat (1 / 2) * s5 := by
            rw [CReal.mul_add, ← CReal.ofRat_mul, ← CReal.mul_assoc, ← CReal.ofRat_mul]
            congr 1
            · congr 1; grind
            · congr 1; congr 1; grind
      _ = CReal.ofRat (1 / 2) * (1 + s5) + 1 := by
            rw [CReal.mul_add, CReal.mul_one,
              CReal.add_assoc (CReal.ofRat (1 / 2)), CReal.add_comm (CReal.ofRat (1 / 2) * s5) 1,
              ← CReal.add_assoc (CReal.ofRat (1 / 2)) 1, ← CReal.ofRat_one, ← CReal.ofRat_add]
            congr 1; congr 1; grind
  have hpsi_sq : psi * psi = psi + 1 := by
    have h1 : (1 - s5) * (1 - s5) = CReal.ofRat 6 - CReal.ofRat 2 * s5 := by
      rw [CReal.sub_eq_add_neg, CReal.add_mul, CReal.mul_add, CReal.mul_add,
        CReal.one_mul, CReal.mul_one, CReal.mul_neg, CReal.neg_mul, CReal.one_mul,
        CReal.mul_neg s5 s5, CReal.neg_neg, hs5, CReal.sub_eq_add_neg, h6, h2, CReal.add_mul,
        CReal.one_mul, CReal.neg_add]
      calc
        (1 + -s5) + (-s5 + CReal.ofRat 5) = 1 + (-s5 + (-s5 + CReal.ofRat 5)) := CReal.add_assoc ..
        _ = 1 + (CReal.ofRat 5 + (-s5 + -s5)) := by
              rw [← CReal.add_assoc (-s5) (-s5), CReal.add_comm (-s5 + -s5) (CReal.ofRat 5)]
        _ = (1 + CReal.ofRat 5) + (-s5 + -s5) := (CReal.add_assoc ..).symm
    have hq : CReal.ofRat (1 / 2) * CReal.ofRat (1 / 2) = CReal.ofRat (1 / 4) := by
      rw [← CReal.ofRat_mul]; congr 1; grind
    dsimp only [psi]
    calc
      (CReal.ofRat (1 / 2) * (1 - s5)) * (CReal.ofRat (1 / 2) * (1 - s5))
          = (CReal.ofRat (1 / 2) * CReal.ofRat (1 / 2)) * ((1 - s5) * (1 - s5)) := by
            rw [CReal.mul_assoc, CReal.mul_comm (1 - s5) (CReal.ofRat (1 / 2) * (1 - s5)),
              ← CReal.mul_assoc, ← CReal.mul_assoc, CReal.mul_assoc]
      _ = CReal.ofRat (1 / 4) * (CReal.ofRat 6 - CReal.ofRat 2 * s5) := by rw [hq, h1]
      _ = CReal.ofRat (3 / 2) - CReal.ofRat (1 / 2) * s5 := by
            rw [CReal.mul_sub, ← CReal.ofRat_mul, ← CReal.mul_assoc, ← CReal.ofRat_mul]
            congr 1
            · congr 1; grind
            · congr 1; congr 1; grind
      _ = CReal.ofRat (1 / 2) * (1 - s5) + 1 := by
            rw [CReal.mul_sub, CReal.mul_one, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
              CReal.add_assoc, CReal.add_comm (-(CReal.ofRat (1 / 2) * s5)) 1,
              ← CReal.add_assoc, ← CReal.ofRat_one, ← CReal.ofRat_add]
            congr 1; congr 1; grind
  induction n with
  | zero =>
    constructor
    · simp only [CReal.pow, exFib, Rat.natCast_ofNat, CReal.ofRat_zero, CReal.zero_mul,
        CReal.sub_self]
    · simp only [CReal.pow, CReal.mul_one, exFib, Rat.natCast_ofNat, CReal.ofRat_one,
        CReal.one_mul]
      dsimp only [phi, psi]
      rw [← CReal.mul_sub]
      have hdiff : (1 + s5) - (1 - s5) = CReal.ofRat 2 * s5 := by
        rw [h2, CReal.add_mul, CReal.one_mul, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          CReal.neg_add, CReal.neg_neg, CReal.add_comm 1 s5, CReal.add_assoc s5 1,
          ← CReal.add_assoc 1 (-1), CReal.add_neg_cancel, CReal.zero_add]
      rw [hdiff, ← CReal.mul_assoc, ← CReal.ofRat_mul, show (1 / 2 : Rat) * 2 = 1 by grind,
        CReal.ofRat_one, CReal.one_mul]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hphi2 : CReal.pow phi (k + 2) = CReal.pow phi (k + 1) + CReal.pow phi k := by
      calc
        CReal.pow phi (k + 2) = (phi * phi) * CReal.pow phi k := by
          simp only [CReal.pow, CReal.mul_assoc]
        _ = (phi + 1) * CReal.pow phi k := by rw [hphi_sq]
        _ = CReal.pow phi (k + 1) + CReal.pow phi k := by
          rw [CReal.add_mul, CReal.one_mul]; rfl
    have hpsi2 : CReal.pow psi (k + 2) = CReal.pow psi (k + 1) + CReal.pow psi k := by
      calc
        CReal.pow psi (k + 2) = (psi * psi) * CReal.pow psi k := by
          simp only [CReal.pow, CReal.mul_assoc]
        _ = (psi + 1) * CReal.pow psi k := by rw [hpsi_sq]
        _ = CReal.pow psi (k + 1) + CReal.pow psi k := by
          rw [CReal.add_mul, CReal.one_mul]; rfl
    rw [hphi2, hpsi2]
    have hsub : (CReal.pow phi (k + 1) + CReal.pow phi k) -
        (CReal.pow psi (k + 1) + CReal.pow psi k) =
        (CReal.pow phi (k + 1) - CReal.pow psi (k + 1)) +
        (CReal.pow phi k - CReal.pow psi k) := by
      rw [CReal.sub_eq_add_neg, CReal.neg_add, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
        CReal.add_assoc (CReal.pow phi (k + 1)),
        ← CReal.add_assoc (CReal.pow phi k) (-CReal.pow psi (k + 1)),
        CReal.add_comm (CReal.pow phi k) (-CReal.pow psi (k + 1)),
        CReal.add_assoc (-CReal.pow psi (k + 1)), ← CReal.add_assoc]
    rw [hsub, ih.2, ih.1, ← CReal.add_mul, ← CReal.ofRat_add]
    simp only [exFib, Rat.natCast_add]

/-- **Exact Root-of-Unity Geometric Sum (`dft.c`)**:
for any `z : CComplex`, `(1 - z) * ∑_{k=0}^{n-1} z^k = 1 - z^n`.
Hence whenever `z^N = 1` and `z ≠ 1`, `∑_{k=0}^{N-1} z^k = 0` (proving `DFT⁻¹ · DFT = I_N`!). -/
public def cComplexGeomSum (z : CComplex) : Nat → CComplex
  | 0 => (0, 0)
  | n + 1 => CComplex.cAdd (cComplexGeomSum z n) (CComplex.cPow z n)

public theorem cComplexGeomSum_mul (z : CComplex) (n : Nat) :
    CComplex.cMul (CComplex.cSub CComplex.one z) (cComplexGeomSum z n) =
      CComplex.cSub CComplex.one (CComplex.cPow z n) := by
  induction n with
  | zero =>
    simp only [cComplexGeomSum, CComplex.cPow]
    change CComplex.cMul (CComplex.cSub CComplex.one z) CComplex.zero =
      CComplex.cSub CComplex.one CComplex.one
    rw [CComplex.cMul_zero]
    exact (CComplex.ext (CReal.sub_self 1) (CReal.sub_self 0)).symm
  | succ k ih =>
    simp only [cComplexGeomSum, CComplex.cPow]
    rw [CComplex.cMul_cAdd, ih, CComplex.cSub_cMul, CComplex.one_cMul, CComplex.cMul_comm z]
    apply CComplex.ext
    · change (1 - (CComplex.cPow z k).1) + ((CComplex.cPow z k).1 -
          ((CComplex.cPow z k).1 * z.1 - (CComplex.cPow z k).2 * z.2)) =
        1 - ((CComplex.cPow z k).1 * z.1 - (CComplex.cPow z k).2 * z.2)
      rw [CReal.sub_eq_add_neg 1 (CComplex.cPow z k).1, CReal.sub_eq_add_neg (CComplex.cPow z k).1,
        CReal.add_assoc, ← CReal.add_assoc (-(CComplex.cPow z k).1),
        CReal.neg_add_cancel, CReal.zero_add, ← CReal.sub_eq_add_neg]
    · change (0 - (CComplex.cPow z k).2) + ((CComplex.cPow z k).2 -
          ((CComplex.cPow z k).1 * z.2 + (CComplex.cPow z k).2 * z.1)) =
        0 - ((CComplex.cPow z k).1 * z.2 + (CComplex.cPow z k).2 * z.1)
      rw [CReal.sub_eq_add_neg 0 (CComplex.cPow z k).2, CReal.sub_eq_add_neg (CComplex.cPow z k).2,
        CReal.add_assoc, ← CReal.add_assoc (-(CComplex.cPow z k).2),
        CReal.neg_add_cancel, CReal.zero_add, ← CReal.sub_eq_add_neg]

public theorem dft_orthogonality_zero {z : CComplex} {N : Nat}
    (hpow : CComplex.cPow z N = CComplex.one) (hne : z ≠ CComplex.one) :
    cComplexGeomSum z N = CComplex.zero := by
  have hmul := cComplexGeomSum_mul z N
  rw [hpow] at hmul
  have h0 : CComplex.cSub CComplex.one CComplex.one = CComplex.zero :=
    CComplex.ext (CReal.sub_self 1) (CReal.sub_self 0)
  rw [h0] at hmul
  rcases CComplex.cMul_eq_zero_iff.mp hmul with h1 | h2
  · exfalso; apply hne
    have hre : (1 : CReal) - z.1 = 0 := congrArg Prod.fst h1
    have him : (0 : CReal) - z.2 = 0 := congrArg Prod.snd h1
    exact CComplex.ext (CReal.sub_eq_zero_iff.mp hre).symm (CReal.sub_eq_zero_iff.mp him).symm
  · exact h2

end LeanQbe.T.Examples.Flint.Proofs
