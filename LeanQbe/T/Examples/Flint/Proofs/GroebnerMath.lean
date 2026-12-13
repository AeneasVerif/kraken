/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mathlib Mathematical Theory of Multivariate Gröbner Bases (`Flint/Proofs/GroebnerMath.lean`)

Zero-Mathlib, `<= std3`, `0`-`sorry` proofs over `Ref/Groebner.lean`, `Ref/Poly.lean`,
`Proofs/FmpzMpolyMath.lean`, and `Proofs/RealAlgebra.lean`:
1. Monomial-order & exponent LCM/disjointness lemmas (`lex`, `grlex`, `grevlex`).
2. `gbScale` / `gbMulTerm` / `gbLinearComb` bridges to `FmpzMpolyMath` & `evalMpoly` / `evalMpolyC`.
3. Ideal zero-vanishing (`evalMpolyC_eq_zero_of_inIdealQ`), non-monic division invariance, and
   `CaField` fraction preservation (`caReduceQ_preserves_div`).
4. Ideal closure (`InIdealQ` ring closure) & Gröbner-basis ideal-membership completeness
   (`groebner_ideal_mem_iff_rem_zero`).
5. Proof-carrying certificate soundness (`idealMemCert_sound`, `nullstellensatzCert_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

public section

private theorem canonLenOk {p : FmpzMpoly} (h : mpolyIsCanonical p) : mpolyExpLenOk p :=
  fun t ht => (h.1 t ht).2

private theorem gbConst_nvars (nv : Nat) (d : Int) : (mpolyConst nv d).nvars = nv := by
  unfold mpolyConst
  split <;> rfl

private theorem cMul_zero_pair (z : CComplex) : CComplex.cMul z (0, 0) = (0, 0) :=
  CComplex.cMul_zero z

private theorem mem_zipWith_ex {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β)
    {z : γ} (hz : z ∈ List.zipWith f xs ys) :
    ∃ x y, (x, y) ∈ xs.zip ys ∧ f x y = z := by
  induction xs generalizing ys with
  | nil => simp at hz
  | cons a as ih =>
    cases ys with
    | nil => simp at hz
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | htl
      · exact ⟨a, b, List.Mem.head _, rfl⟩
      · rcases ih bs htl with ⟨x, y, hxy, rfl⟩
        exact ⟨x, y, List.Mem.tail _ hxy, rfl⟩

/-! ## 1. Exponent LCM, Disjointness, & Monomial Orders -/

theorem mpolyExpLcm_length (a b : MpolyExp) (h : a.length = b.length) :
    (mpolyExpLcm a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [mpolyExpLcm, List.length_cons] at h ⊢
      exact congrArg (· + 1) (ih ys (Nat.succ.inj h))

theorem mpolyExpLcm_comm (a b : MpolyExp) : mpolyExpLcm a b = mpolyExpLcm b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [mpolyExpLcm, Nat.max_comm x y, ih ys]

theorem mpolyExpLcm_divides_left (a b : MpolyExp) (h : a.length = b.length) :
    mpolyExpDivides (mpolyExpLcm a b) a = true := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [mpolyExpLcm, mpolyExpDivides, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_max_left x y, ih ys (Nat.succ.inj h)⟩

theorem mpolyExpLcm_divides_right (a b : MpolyExp) (h : a.length = b.length) :
    mpolyExpDivides (mpolyExpLcm a b) b = true := by
  rw [mpolyExpLcm_comm]
  exact mpolyExpLcm_divides_left b a h.symm

theorem mpolyExpLcm_minimal (a b c : MpolyExp)
    (ha : mpolyExpDivides c a = true) (hb : mpolyExpDivides c b = true) :
    mpolyExpDivides c (mpolyExpLcm a b) = true := by
  induction a generalizing b c with
  | nil =>
    cases c with
    | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp [mpolyExpDivides] at hb
    | cons _ _ => simp [mpolyExpDivides] at ha
  | cons x xs ih =>
    cases c with
    | nil => simp [mpolyExpDivides] at ha
    | cons z zs =>
      cases b with
      | nil => simp [mpolyExpDivides] at hb
      | cons y ys =>
        simp only [mpolyExpDivides, Bool.and_eq_true, decide_eq_true_eq] at ha hb
        simp only [mpolyExpLcm, mpolyExpDivides, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.max_le.mpr ⟨ha.1, hb.1⟩, ih ys zs ha.2 hb.2⟩

theorem mpolyExpAdd_sub_lcm_left (a b : MpolyExp) (h : a.length = b.length) :
    mpolyExpAdd (mpolyExpSub (mpolyExpLcm a b) a) a = mpolyExpLcm a b :=
  mpolyExpAdd_sub_cancel (mpolyExpLcm_divides_left a b h)

theorem mpolyExpAdd_sub_lcm_right (a b : MpolyExp) (h : a.length = b.length) :
    mpolyExpAdd (mpolyExpSub (mpolyExpLcm a b) b) b = mpolyExpLcm a b :=
  mpolyExpAdd_sub_cancel (mpolyExpLcm_divides_right a b h)

theorem mpolyExpDisjoint_comm (a b : MpolyExp) :
    mpolyExpDisjoint a b = mpolyExpDisjoint b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [mpolyExpDisjoint, Bool.or_comm (decide (x = 0)) (decide (y = 0)), ih ys]

theorem mpolyExpDisjoint_lcm_eq_add (a b : MpolyExp) (hd : mpolyExpDisjoint a b = true) :
    mpolyExpLcm a b = mpolyExpAdd a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [mpolyExpDisjoint] at hd
    | cons y ys =>
      simp only [mpolyExpDisjoint, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
      simp only [mpolyExpLcm, mpolyExpAdd, ih ys hd.2]
      rcases hd.1 with rfl | rfl <;> simp

theorem mpolyExpCmpRevAux_refl (a : MpolyExp) : mpolyExpCmpRevAux a a = .eq := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [mpolyExpCmpRevAux, ih]

theorem mpolyExpCmpRevAux_swap (a b : MpolyExp) :
    mpolyExpCmpRevAux a b = (mpolyExpCmpRevAux b a).swap := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [mpolyExpCmpRevAux, ih ys]
      cases mpolyExpCmpRevAux ys xs with
      | lt => rfl
      | gt => rfl
      | eq =>
        by_cases h1 : x < y
        · have h2 : ¬ y < x := Nat.lt_asymm h1
          simp [h1, h2]
        · by_cases h2 : y < x
          · simp [h1, h2]
          · simp [h1, h2]

theorem MonomialOrder.cmp_refl (ord : MonomialOrder) (a : MpolyExp) :
    ord.cmp a a = .eq := by
  cases ord with
  | lex => exact mpolyExpCmp_refl a
  | grlex => simp [MonomialOrder.cmp, mpolyExpCmp_refl]
  | grevlex => simp [MonomialOrder.cmp, mpolyExpCmpRevAux_refl]

theorem MonomialOrder.cmp_swap (ord : MonomialOrder) (a b : MpolyExp) :
    ord.cmp a b = (ord.cmp b a).swap := by
  cases ord with
  | lex => exact mpolyExpCmp_swap b a
  | grlex =>
    simp only [MonomialOrder.cmp]
    by_cases h1 : mpolyExpTotalDeg a < mpolyExpTotalDeg b
    · have h2 : ¬ mpolyExpTotalDeg b < mpolyExpTotalDeg a := Nat.lt_asymm h1
      simp [h1, h2]
    · by_cases h2 : mpolyExpTotalDeg b < mpolyExpTotalDeg a
      · simp [h1, h2]
      · simp [h1, h2, mpolyExpCmp_swap b a]
  | grevlex =>
    simp only [MonomialOrder.cmp]
    by_cases h1 : mpolyExpTotalDeg a < mpolyExpTotalDeg b
    · have h2 : ¬ mpolyExpTotalDeg b < mpolyExpTotalDeg a := Nat.lt_asymm h1
      simp [h1, h2]
    · by_cases h2 : mpolyExpTotalDeg b < mpolyExpTotalDeg a
      · simp [h1, h2]
      · simp [h1, h2, mpolyExpCmpRevAux_swap a b]

/-! ## 2. Bridges for `gbScale`, `gbMulTerm`, `gbLinearComb`, & `evalMpoly` / `evalMpolyC` -/

theorem gbScale_eq_mpolyScale (c : Int) (p : FmpzMpoly) :
    gbScale c p = mpolyScale c p := rfl

theorem gbMulTerm_eq_mpolyMulTerm (c : Int) (e : MpolyExp) (p : FmpzMpoly) :
    gbMulTerm c e p = mpolyMulTerm p c e := by
  unfold gbMulTerm mpolyMulTerm
  congr 1; congr 1
  apply List.map_congr_left
  intro t _
  simp only [Int.mul_comm c t.coeff, mpolyExpAdd_comm e t.exp]

theorem gbScale_isCanonical (c : Int) (p : FmpzMpoly) (hp : mpolyIsCanonical p) :
    mpolyIsCanonical (gbScale c p) :=
  mpolyScale_isCanonical c (canonLenOk hp)

theorem gbMulTerm_isCanonical (c : Int) (e : MpolyExp) (p : FmpzMpoly)
    (he : e.length = p.nvars) (hp : mpolyIsCanonical p) :
    mpolyIsCanonical (gbMulTerm c e p) := by
  rw [gbMulTerm_eq_mpolyMulTerm]
  exact mpolyMulTerm_isCanonical c (canonLenOk hp) he

private theorem gbLinearComb_foldl_isCanonical (acc : FmpzMpoly)
    (ps : List (FmpzMpoly × FmpzMpoly)) (nv : Nat)
    (haccNv : acc.nvars = nv) (haccC : mpolyIsCanonical acc)
    (hps : ∀ p ∈ ps, p.1.nvars = nv ∧ mpolyIsCanonical p.1 ∧
      p.2.nvars = nv ∧ mpolyIsCanonical p.2) :
    let res := ps.foldl (fun a p => mpolyAdd a (mpolyMul p.1 p.2)) acc
    res.nvars = nv ∧ mpolyIsCanonical res := by
  induction ps generalizing acc with
  | nil => exact ⟨haccNv, haccC⟩
  | cons hd tl ih =>
    have hhd := hps hd (List.Mem.head _)
    have hmulC : mpolyIsCanonical (mpolyMul hd.1 hd.2) :=
      mpolyMul_isCanonical (canonLenOk hhd.2.1) (canonLenOk hhd.2.2.2) (hhd.1.trans hhd.2.2.1.symm)
    have hmulNv : (mpolyMul hd.1 hd.2).nvars = nv := hhd.1
    have haddC : mpolyIsCanonical (mpolyAdd acc (mpolyMul hd.1 hd.2)) :=
      mpolyAdd_isCanonical (canonLenOk haccC) (canonLenOk hmulC) (haccNv.trans hmulNv.symm)
    exact ih (mpolyAdd acc (mpolyMul hd.1 hd.2)) haccNv haddC
      (fun p hp => hps p (List.Mem.tail _ hp))

theorem gbLinearComb_isCanonical (nv : Nat) (qs gs : List FmpzMpoly)
    (hqs : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hgs : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    (gbLinearComb nv qs gs).nvars = nv ∧ mpolyIsCanonical (gbLinearComb nv qs gs) := by
  apply gbLinearComb_foldl_isCanonical (mpolyZero nv) (qs.zip gs) nv rfl (mpolyZero_isCanonical nv)
  intro p hp
  have h1 := hqs p.1 (List.of_mem_zip hp).1
  have h2 := hgs p.2 (List.of_mem_zip hp).2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

theorem gbLinearComb_nil (nv : Nat) : gbLinearComb nv [] [] = mpolyZero nv := rfl

private theorem gbLinearComb_foldl_shift (nv : Nat) (acc : FmpzMpoly)
    (ps : List (FmpzMpoly × FmpzMpoly))
    (haccNv : acc.nvars = nv) (haccC : mpolyIsCanonical acc)
    (hps : ∀ p ∈ ps, p.1.nvars = nv ∧ mpolyIsCanonical p.1 ∧
      p.2.nvars = nv ∧ mpolyIsCanonical p.2) :
    ps.foldl (fun a p => mpolyAdd a (mpolyMul p.1 p.2)) acc =
    mpolyAdd acc (ps.foldl (fun a p => mpolyAdd a (mpolyMul p.1 p.2)) (mpolyZero nv)) := by
  induction ps generalizing acc with
  | nil =>
    simp only [List.foldl_nil]
    have h0 : mpolyZero nv = mpolyZero acc.nvars := by rw [haccNv]
    rw [h0]
    exact (mpolyAdd_zero haccC).symm
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    have hhd := hps hd (List.Mem.head _)
    have hmulC : mpolyIsCanonical (mpolyMul hd.1 hd.2) :=
      mpolyMul_isCanonical (canonLenOk hhd.2.1) (canonLenOk hhd.2.2.2) (hhd.1.trans hhd.2.2.1.symm)
    have hmulNv : (mpolyMul hd.1 hd.2).nvars = nv := hhd.1
    have htl := fun p hp => hps p (List.Mem.tail _ hp)
    have haddC : mpolyIsCanonical (mpolyAdd acc (mpolyMul hd.1 hd.2)) :=
      mpolyAdd_isCanonical (canonLenOk haccC) (canonLenOk hmulC) (haccNv.trans hmulNv.symm)
    have htlR := gbLinearComb_foldl_isCanonical (mpolyZero nv) tl nv rfl
      (mpolyZero_isCanonical nv) htl
    have hz : mpolyAdd (mpolyZero nv) (mpolyMul hd.1 hd.2) = mpolyMul hd.1 hd.2 := by
      have h0 : mpolyZero nv = mpolyZero (mpolyMul hd.1 hd.2).nvars := by rw [hmulNv]
      rw [h0]; exact mpolyZero_add hmulC
    rw [ih (mpolyAdd acc (mpolyMul hd.1 hd.2)) haccNv haddC htl]
    rw [hz, ih (mpolyMul hd.1 hd.2) hmulNv hmulC htl]
    exact mpolyAdd_assoc (canonLenOk haccC) (canonLenOk hmulC) (canonLenOk htlR.2)
      (haccNv.trans hmulNv.symm) (hmulNv.trans htlR.1.symm)

theorem gbLinearComb_cons (nv : Nat) (q g : FmpzMpoly) (qs gs : List FmpzMpoly)
    (hq : q.nvars = nv ∧ mpolyIsCanonical q)
    (hg : g.nvars = nv ∧ mpolyIsCanonical g)
    (hqs : ∀ q' ∈ qs, q'.nvars = nv ∧ mpolyIsCanonical q')
    (hgs : ∀ g' ∈ gs, g'.nvars = nv ∧ mpolyIsCanonical g') :
    gbLinearComb nv (q :: qs) (g :: gs) =
    mpolyAdd (mpolyMul q g) (gbLinearComb nv qs gs) := by
  simp only [gbLinearComb, List.zip_cons_cons, List.foldl_cons]
  have hmulC : mpolyIsCanonical (mpolyMul q g) :=
    mpolyMul_isCanonical (canonLenOk hq.2) (canonLenOk hg.2) (hq.1.trans hg.1.symm)
  have hz : mpolyAdd (mpolyZero nv) (mpolyMul q g) = mpolyMul q g := by
    have h0 : mpolyZero nv = mpolyZero (mpolyMul q g).nvars := by
      rw [show (mpolyMul q g).nvars = nv from hq.1]
    rw [h0]; exact mpolyZero_add hmulC
  rw [hz]
  exact gbLinearComb_foldl_shift nv (mpolyMul q g) (qs.zip gs) hq.1 hmulC (fun p hp =>
    let h1 := hqs p.1 (List.of_mem_zip hp).1
    let h2 := hgs p.2 (List.of_mem_zip hp).2
    ⟨h1.1, h1.2, h2.1, h2.2⟩)

/-! ### `evalMpolyC` Homomorphism Bridge via `RealAlgebra.evalMpolyComplex` -/

private theorem caComplexPow_eq_cPow (z : CComplex) (e : Nat) :
    caComplexPow z e = CComplex.cPow z e := by
  induction e with
  | zero => rfl
  | succ k ih =>
    simp only [caComplexPow, CComplex.cPow, ih]
    exact CComplex.cMul_comm _ _

private theorem evalMonomialCAux_eq_complex (v : Nat → CComplex) (idx : Nat) (e : MpolyExp) :
    evalMonomialCAux v idx e = evalMonomialComplexAux idx e v := by
  induction e generalizing idx with
  | nil => rfl
  | cons a as ih =>
    simp only [evalMonomialCAux, evalMonomialComplexAux, caComplexPow_eq_cPow, ih]

private theorem evalMpolyC_foldl_shift (ts : List MpolyTerm) (v : Nat → CComplex)
    (acc : CComplex) :
    ts.foldl (fun a t =>
      CComplex.cAdd a (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
        (evalMonomialCAux v 0 t.exp))) acc =
    CComplex.cAdd acc (evalMpolyTermsComplex ts v) := by
  induction ts generalizing acc with
  | nil =>
    simp only [List.foldl_nil, evalMpolyTermsComplex]
    exact (cAdd_zero_pair acc).symm
  | cons t ts ih =>
    simp only [List.foldl_cons, evalMpolyTermsComplex]
    rw [ih, evalMonomialCAux_eq_complex]
    exact CComplex.cAdd_assoc acc _ _

theorem evalMpolyC_eq_evalMpolyComplex (p : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyC p v = evalMpolyComplex p v := by
  unfold evalMpolyC evalMpolyComplex
  rw [evalMpolyC_foldl_shift]
  exact zero_cAdd_pair _

theorem gbEvalMpolyC_zero (nv : Nat) (v : Nat → CComplex) :
    evalMpolyC (mpolyZero nv) v = (0, 0) := rfl

theorem gbEvalMpolyC_one (nv : Nat) (v : Nat → CComplex) :
    evalMpolyC (mpolyOne nv) v = (1, 0) := by
  rw [evalMpolyC_eq_evalMpolyComplex]
  have hrep : ∀ idx k, evalMonomialComplexAux idx (List.replicate k 0) v = (1, 0) := by
    intro idx k
    induction k generalizing idx with
    | zero => rfl
    | succ m ih =>
      simp only [List.replicate_succ, evalMonomialComplexAux, CComplex.cPow, ih]
      exact one_cMul_pair (1, 0)
  simp only [evalMpolyComplex, mpolyOne, evalMpolyTermsComplex, evalMonomialComplex, hrep]
  have h1 : CComplex.ofRat ((1 : Int) : Rat) = (1, 0) := by
    simp [CComplex.ofRat, CReal.ofRat_one]
  rw [h1, cMul_one_pair, CComplex.cAdd_zero]

theorem gbEvalMpolyC_canon (p : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyC (mpolyCanon p) v = evalMpolyC p v := by
  rw [evalMpolyC_eq_evalMpolyComplex, evalMpolyC_eq_evalMpolyComplex]
  exact evalMpolyComplex_canon p v

theorem gbEvalMpolyC_add (a b : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyC (mpolyAdd a b) v = CComplex.cAdd (evalMpolyC a v) (evalMpolyC b v) := by
  rw [evalMpolyC_eq_evalMpolyComplex, evalMpolyC_eq_evalMpolyComplex,
    evalMpolyC_eq_evalMpolyComplex]
  exact evalMpolyComplex_add a b v

theorem gbEvalMpolyC_neg (a : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyC (mpolyNeg a) v = CComplex.cNeg (evalMpolyC a v) := by
  rw [evalMpolyC_eq_evalMpolyComplex, evalMpolyC_eq_evalMpolyComplex]
  exact evalMpolyComplex_neg a v

theorem gbEvalMpolyC_sub (a b : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyC (mpolySub a b) v = CComplex.cSub (evalMpolyC a v) (evalMpolyC b v) := by
  rw [evalMpolyC_eq_evalMpolyComplex, evalMpolyC_eq_evalMpolyComplex,
    evalMpolyC_eq_evalMpolyComplex]
  exact evalMpolyComplex_sub a b v

theorem gbEvalMpolyC_mul (a b : FmpzMpoly) (v : Nat → CComplex)
    (ha : mpolyExpLenOk a) (hb : mpolyExpLenOk b) (hnv : a.nvars = b.nvars) :
    evalMpolyC (mpolyMul a b) v = CComplex.cMul (evalMpolyC a v) (evalMpolyC b v) := by
  rw [evalMpolyC_eq_evalMpolyComplex, evalMpolyC_eq_evalMpolyComplex,
    evalMpolyC_eq_evalMpolyComplex]
  have hb' : ∀ t ∈ b.terms, t.exp.length = a.nvars := fun t ht => (hb t ht).trans hnv.symm
  exact evalMpolyComplex_mul ha hb' v

theorem evalMpolyC_gbScale (c : Int) (p : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyC (gbScale c p) v =
    CComplex.cMul (CReal.ofRat (c : Rat), 0) (evalMpolyC p v) := by
  unfold gbScale
  rw [gbEvalMpolyC_canon, evalMpolyC_eq_evalMpolyComplex, evalMpolyC_eq_evalMpolyComplex]
  unfold evalMpolyComplex
  induction p.terms with
  | nil =>
    simp only [List.map_nil, evalMpolyTermsComplex]
    exact (CComplex.cMul_zero _).symm
  | cons t ts ih =>
    simp only [List.map_cons, evalMpolyTermsComplex]
    rw [ih, CComplex.cMul_cAdd]
    congr 1
    rw [← CComplex.cMul_assoc]
    congr 1
    have hmul : ((c * t.coeff : Int) : Rat) = (c : Rat) * (t.coeff : Rat) :=
      Rat.intCast_mul c t.coeff
    simp only [CComplex.ofRat, CComplex.cMul, hmul, CReal.ofRat_mul, CReal.mul_zero,
      CReal.zero_mul, CReal.sub_zero, CReal.add_zero]

private theorem evalMpolyC_gbLinearComb_zero_aux (acc : FmpzMpoly)
    (ps : List (FmpzMpoly × FmpzMpoly)) (v : Nat → CComplex)
    (hacc : evalMpolyC acc v = (0, 0))
    (hps : ∀ p ∈ ps, mpolyExpLenOk p.1 ∧ mpolyExpLenOk p.2 ∧ p.1.nvars = p.2.nvars ∧
      evalMpolyC p.2 v = (0, 0)) :
    evalMpolyC (ps.foldl (fun a p => mpolyAdd a (mpolyMul p.1 p.2)) acc) v = (0, 0) := by
  induction ps generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    have hhd := hps hd (List.Mem.head _)
    apply ih (mpolyAdd acc (mpolyMul hd.1 hd.2))
    · rw [gbEvalMpolyC_add, hacc, gbEvalMpolyC_mul hd.1 hd.2 v hhd.1 hhd.2.1 hhd.2.2.1,
        hhd.2.2.2, cMul_zero_pair, zero_cAdd_pair]
    · exact fun p hp => hps p (List.Mem.tail _ hp)

theorem evalMpolyC_gbLinearComb_zero (nv : Nat) (qs gs : List FmpzMpoly) (v : Nat → CComplex)
    (hqs : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hgs : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g ∧ evalMpolyC g v = (0, 0)) :
    evalMpolyC (gbLinearComb nv qs gs) v = (0, 0) := by
  apply evalMpolyC_gbLinearComb_zero_aux (mpolyZero nv) (qs.zip gs) v rfl
  intro p hp
  have h1 := hqs p.1 (List.of_mem_zip hp).1
  have h2 := hgs p.2 (List.of_mem_zip hp).2
  exact ⟨canonLenOk h1.2, canonLenOk h2.2.1, h1.1.trans h2.1.symm, h2.2.2⟩

private theorem cComplex_scale_pos_eq_zero_iff (d : Int) (hd : 0 < d) (z : CComplex) :
    CComplex.cMul (CReal.ofRat (d : Rat), 0) z = (0, 0) ↔ z = (0, 0) := by
  constructor
  · intro h
    have hdq : (d : Rat) ≠ 0 := by
      intro h0
      have : d = 0 := by exact_mod_cast h0
      omega
    have hdr : CReal.ofRat (d : Rat) ≠ 0 := by
      intro h0
      exact hdq (CReal.ofRat_inj.mp (h0.trans CReal.ofRat_zero.symm))
    have hre : CReal.ofRat (d : Rat) * z.1 = 0 := by
      have h1 := congrArg Prod.fst h
      simp only [CComplex.cMul, CReal.zero_mul, CReal.sub_zero] at h1
      exact h1
    have him : CReal.ofRat (d : Rat) * z.2 = 0 := by
      have h2 := congrArg Prod.snd h
      simp only [CComplex.cMul, CReal.zero_mul, CReal.add_zero] at h2
      exact h2
    have hcancel : ∀ x : CReal, CReal.ofRat (d : Rat) * x = 0 → x = 0 := by
      intro x hx
      have hinv := congrArg ((CReal.ofRat (d : Rat))⁻¹ * ·) hx
      rw [← CReal.mul_assoc, CReal.inv_mul_cancel hdr, CReal.one_mul, CReal.mul_zero] at hinv
      exact hinv
    exact Prod.ext (hcancel z.1 hre) (hcancel z.2 him)
  · intro hz; rw [hz]; exact cMul_zero_pair _

/-! ## 3. Zero-Vanishing Soundness & `CaField` Non-Monic Fraction Preservation -/

/-- **Fundamental Ideal Zero-Vanishing Soundness (`CComplex`):**
If every generator `g ∈ G` vanishes at `v : Nat → CComplex` and `f ∈ ⟨G⟩ ⊆ ℚ[x_0,…,x_{n-1}]`,
then `f` vanishes at `v`. -/
theorem evalMpolyC_eq_zero_of_inIdealQ (G : List FmpzMpoly) (f : FmpzMpoly) (v : Nat → CComplex)
    (hG : ∀ g ∈ G, g.nvars = f.nvars ∧ mpolyIsCanonical g ∧ evalMpolyC g v = (0, 0))
    (hMem : InIdealQ G f) :
    evalMpolyC f v = (0, 0) := by
  obtain ⟨d, qs, hd, _, hqs, heq⟩ := hMem
  have h1 : evalMpolyC (gbScale d f) v = (0, 0) := by
    rw [heq]
    exact evalMpolyC_gbLinearComb_zero f.nvars qs G v hqs hG
  rw [evalMpolyC_gbScale] at h1
  exact (cComplex_scale_pos_eq_zero_iff d hd (evalMpolyC f v)).mp h1

/-- Non-monic cofactor division preserves complex evaluation up to positive integer scale `d > 0`
on the common zero locus `V(G)`. -/
theorem evalMpolyC_of_divremIdealQ (d : Int) (qs : List FmpzMpoly) (r f : FmpzMpoly)
    (G : List FmpzMpoly) (v : Nat → CComplex)
    (hG : ∀ g ∈ G, g.nvars = f.nvars ∧ mpolyIsCanonical g ∧ evalMpolyC g v = (0, 0))
    (hDiv : mpolyDivremIdealQSpec d qs r f G) :
    CComplex.cMul (CReal.ofRat (d : Rat), 0) (evalMpolyC f v) = evalMpolyC r v := by
  obtain ⟨_, _, _, _, hqs, _, heq⟩ := hDiv
  have h1 := congrArg (fun p => evalMpolyC p v) heq
  rw [evalMpolyC_gbScale, gbEvalMpolyC_add,
    evalMpolyC_gbLinearComb_zero f.nvars qs G v hqs hG, zero_cAdd_pair] at h1
  exact h1

/-- Non-monic division preserves exact zero-testing on `V(G)`: `f(v) = 0 ↔ r(v) = 0`. -/
theorem evalMpolyC_eq_zero_iff_of_divremIdealQ (d : Int) (qs : List FmpzMpoly) (r f : FmpzMpoly)
    (G : List FmpzMpoly) (v : Nat → CComplex)
    (hG : ∀ g ∈ G, g.nvars = f.nvars ∧ mpolyIsCanonical g ∧ evalMpolyC g v = (0, 0))
    (hDiv : mpolyDivremIdealQSpec d qs r f G) :
    evalMpolyC f v = (0, 0) ↔ evalMpolyC r v = (0, 0) := by
  rw [← evalMpolyC_of_divremIdealQ d qs r f G v hG hDiv]
  exact (cComplex_scale_pos_eq_zero_iff d hDiv.1 (evalMpolyC f v)).symm

/-- **`CaField` Non-Monic Fraction-Reduction Soundness:**
Reducing numerator (`d_n · num = ∑ q_i g_i + r_n`) and denominator (`d_d · den = ∑ p_i g_i + r_d`)
modulo any non-monic ideal `G` and cross-scaling `(d_d · r_n) / (d_n · r_d)` preserves
`caComplexDiv (evalMpolyC num v) (evalMpolyC den v)` identically on `V(G)`. -/
theorem caReduceQ_preserves_div (dn dd : Int) (qn qd : List FmpzMpoly)
    (rn rd num den : FmpzMpoly) (G : List FmpzMpoly) (v : Nat → CComplex)
    (hnv : num.nvars = den.nvars)
    (hG : ∀ g ∈ G, g.nvars = num.nvars ∧ mpolyIsCanonical g ∧ evalMpolyC g v = (0, 0))
    (hNum : mpolyDivremIdealQSpec dn qn rn num G)
    (hDen : mpolyDivremIdealQSpec dd qd rd den G) :
    let num' := gbScale dd rn
    let den' := gbScale dn rd
    (evalMpolyC den v = (0, 0) ↔ evalMpolyC den' v = (0, 0)) ∧
    caComplexDiv (evalMpolyC num' v) (evalMpolyC den' v) =
      caComplexDiv (evalMpolyC num v) (evalMpolyC den v) := by
  have hGd : ∀ g ∈ G, g.nvars = den.nvars ∧ mpolyIsCanonical g ∧ evalMpolyC g v = (0, 0) :=
    fun g hg => let h := hG g hg; ⟨h.1.trans hnv, h.2.1, h.2.2⟩
  have hRn := evalMpolyC_of_divremIdealQ dn qn rn num G v hG hNum
  have hRd := evalMpolyC_of_divremIdealQ dd qd rd den G v hGd hDen
  have hdnPos : 0 < dn := hNum.1
  have hdnNe : (CReal.ofRat (dn : Rat), (0 : CReal)) ≠ (0, 0) := by
    intro h0
    have h1 := congrArg Prod.fst h0
    have h2 : (dn : Rat) = 0 := CReal.ofRat_inj.mp (h1.trans CReal.ofRat_zero.symm)
    have h3 : dn = 0 := by exact_mod_cast h2
    omega
  have hScNe : CComplex.cMul (CReal.ofRat (dd : Rat), 0) (CReal.ofRat (dn : Rat), 0) ≠ (0, 0) := by
    intro h0
    exact hdnNe ((cComplex_scale_pos_eq_zero_iff dd hDen.1 _).mp h0)
  have hN' : evalMpolyC (gbScale dd rn) v =
      CComplex.cMul (CComplex.cMul (CReal.ofRat (dd : Rat), 0) (CReal.ofRat (dn : Rat), 0))
        (evalMpolyC num v) := by
    rw [evalMpolyC_gbScale, ← hRn, CComplex.cMul_assoc]
  have hD' : evalMpolyC (gbScale dn rd) v =
      CComplex.cMul (CComplex.cMul (CReal.ofRat (dd : Rat), 0) (CReal.ofRat (dn : Rat), 0))
        (evalMpolyC den v) := by
    rw [evalMpolyC_gbScale, ← hRd, ← CComplex.cMul_assoc,
      CComplex.cMul_comm (CReal.ofRat (dn : Rat), 0) (CReal.ofRat (dd : Rat), 0)]
  refine ⟨?_, ?_⟩
  · rw [evalMpolyC_gbScale, ← hRd]
    rw [cComplex_scale_pos_eq_zero_iff dn hNum.1, cComplex_scale_pos_eq_zero_iff dd hDen.1]
  · rw [hN', hD']
    by_cases hdz : evalMpolyC den v = (0, 0)
    · rw [hdz, cMul_zero_pair]
      simp only [caComplexDiv, caComplexInv, CReal.mul_zero, CReal.add_zero,
        CReal.neg_zero, CReal.zero_mul]
      rw [cMul_zero_pair, cMul_zero_pair]
    · rw [CComplex.cMul_comm _ (evalMpolyC num v), CComplex.cMul_comm _ (evalMpolyC den v)]
      exact cComplex_cDiv_cancel_right hdz hScNe

private theorem evalMpoly_gbLinearComb_zero_aux (acc : FmpzMpoly)
    (ps : List (FmpzMpoly × FmpzMpoly)) (vals : List Rat)
    (hacc : evalMpoly acc vals = 0)
    (hps : ∀ p ∈ ps, mpolyExpLenOk p.1 ∧ mpolyExpLenOk p.2 ∧ p.1.nvars = p.2.nvars ∧
      evalMpoly p.2 vals = 0) :
    evalMpoly (ps.foldl (fun a p => mpolyAdd a (mpolyMul p.1 p.2)) acc) vals = 0 := by
  induction ps generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    have hhd := hps hd (List.Mem.head _)
    apply ih (mpolyAdd acc (mpolyMul hd.1 hd.2))
    · rw [evalMpoly_add, hacc, evalMpoly_mul hhd.1 hhd.2.1 hhd.2.2.1 vals,
        hhd.2.2.2, Rat.mul_zero, Rat.zero_add]
    · exact fun p hp => hps p (List.Mem.tail _ hp)

/-- Rational-evaluation zero-vanishing (`evalMpoly`). -/
theorem evalMpoly_eq_zero_of_inIdealQ (G : List FmpzMpoly) (f : FmpzMpoly) (vals : List Rat)
    (hG : ∀ g ∈ G, g.nvars = f.nvars ∧ mpolyIsCanonical g ∧ evalMpoly g vals = 0)
    (hMem : InIdealQ G f) :
    evalMpoly f vals = 0 := by
  obtain ⟨d, qs, hd, _, hqs, heq⟩ := hMem
  have h1 : evalMpoly (gbScale d f) vals = 0 := by
    rw [heq]
    apply evalMpoly_gbLinearComb_zero_aux (mpolyZero f.nvars) (qs.zip G) vals (evalMpoly_zero _ _)
    intro p hp
    have h1 := hqs p.1 (List.of_mem_zip hp).1
    have h2 := hG p.2 (List.of_mem_zip hp).2
    exact ⟨canonLenOk h1.2, canonLenOk h2.2.1, h1.1.trans h2.1.symm, h2.2.2⟩
  rw [gbScale_eq_mpolyScale, evalMpoly_scale] at h1
  have hdq : (d : Rat) ≠ 0 := by
    intro h0; have : d = 0 := by exact_mod_cast h0
    omega
  by_cases hf : evalMpoly f vals = 0
  · exact hf
  · have hmul : (d : Rat)⁻¹ * ((d : Rat) * evalMpoly f vals) = 0 := by rw [h1, Rat.mul_zero]
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hdq, Rat.one_mul] at hmul
    exact absurd hmul hf

/-! ## 4. Ideal Closure & Gröbner-Basis Ideal-Membership Completeness -/

theorem inIdealQ_of_divremIdealQ_zero (d : Int) (qs : List FmpzMpoly) (f : FmpzMpoly)
    (G : List FmpzMpoly)
    (hG : ∀ g ∈ G, g.nvars = f.nvars ∧ mpolyIsCanonical g)
    (hDiv : mpolyDivremIdealQSpec d qs (mpolyZero f.nvars) f G) :
    InIdealQ G f := by
  obtain ⟨hd, hlen, _, _, hqs, _, heq⟩ := hDiv
  have hlc := gbLinearComb_isCanonical f.nvars qs G hqs hG
  have hz : mpolyZero f.nvars = mpolyZero (gbLinearComb f.nvars qs G).nvars := by rw [hlc.1]
  rw [hz, mpolyAdd_zero hlc.2] at heq
  exact ⟨d, qs, hd, hlen, hqs, heq⟩

private theorem gbScale_zero_eq (d : Int) (nv : Nat) :
    gbScale d (mpolyZero nv) = mpolyZero nv := rfl

private theorem gbScale_one_eq (p : FmpzMpoly) (hp : mpolyIsCanonical p) :
    gbScale 1 p = p := by
  rw [gbScale_eq_mpolyScale, mpolyScale_eq_mul_const 1 (canonLenOk hp)]
  have h1 : mpolyConst p.nvars 1 = mpolyOne p.nvars := rfl
  rw [h1, mpolyMul_comm (canonLenOk (mpolyOne_isCanonical p.nvars)) (canonLenOk hp) rfl,
    mpolyMul_one hp]

private theorem gbScale_add_eq (d : Int) (a b : FmpzMpoly)
    (ha : mpolyIsCanonical a) (hb : mpolyIsCanonical b) (hnv : a.nvars = b.nvars) :
    gbScale d (mpolyAdd a b) = mpolyAdd (gbScale d a) (gbScale d b) := by
  have hab := mpolyAdd_isCanonical (canonLenOk ha) (canonLenOk hb) hnv
  rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale, gbScale_eq_mpolyScale]
  rw [mpolyScale_eq_mul_const d (canonLenOk hab), mpolyScale_eq_mul_const d (canonLenOk ha),
    mpolyScale_eq_mul_const d (canonLenOk hb)]
  have hcnv : (mpolyConst a.nvars d).nvars = a.nvars := gbConst_nvars a.nvars d
  have hcnv2 : mpolyConst b.nvars d = mpolyConst a.nvars d := by rw [hnv]
  rw [show (mpolyAdd a b).nvars = a.nvars from rfl]
  rw [mpolyMul_add (canonLenOk (mpolyConst_isCanonical a.nvars d)) (canonLenOk ha)
    (canonLenOk hb) hcnv hnv, ← hcnv2]

private theorem gbScale_neg_eq (d : Int) (p : FmpzMpoly) (hp : mpolyIsCanonical p) :
    gbScale d (mpolyNeg p) = mpolyNeg (gbScale d p) := by
  have hnp := mpolyNeg_isCanonical (canonLenOk hp)
  rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale]
  rw [mpolyScale_eq_mul_const d (canonLenOk hnp), mpolyScale_eq_mul_const d (canonLenOk hp)]
  rw [show (mpolyNeg p).nvars = p.nvars from rfl]
  exact mpolyMul_neg (canonLenOk (mpolyConst_isCanonical p.nvars d)) (canonLenOk hp)
    (gbConst_nvars p.nvars d)

private theorem gbScale_sub_eq (d : Int) (a b : FmpzMpoly)
    (ha : mpolyIsCanonical a) (hb : mpolyIsCanonical b) (hnv : a.nvars = b.nvars) :
    gbScale d (mpolySub a b) = mpolySub (gbScale d a) (gbScale d b) := by
  unfold mpolySub
  rw [gbScale_add_eq d a (mpolyNeg b) ha (mpolyNeg_isCanonical (canonLenOk hb)) hnv]
  rw [gbScale_neg_eq d b hb]

private theorem mpolyConst_mul_const (nv : Nat) (d1 d2 : Int) :
    mpolyMul (mpolyConst nv d1) (mpolyConst nv d2) = mpolyConst nv (d1 * d2) := by
  have hnv1 := gbConst_nvars nv d1
  have hnv2 := gbConst_nvars nv d2
  apply mpolyIsCanonical_ext
  · exact mpolyMul_isCanonical (canonLenOk (mpolyConst_isCanonical nv d1))
      (canonLenOk (mpolyConst_isCanonical nv d2)) (hnv1.trans hnv2.symm)
  · exact mpolyConst_isCanonical nv (d1 * d2)
  · exact hnv1.trans (gbConst_nvars nv (d1 * d2)).symm
  · intro e'
    by_cases hd1 : d1 = 0
    · subst hd1; simp [mpolyConst, mpolyMul, mpolyCanon, mpolyCoeffAt]
    · by_cases hd2 : d2 = 0
      · subst hd2; simp [mpolyConst, hd1, mpolyMul, mpolyCanon, mpolyCoeffAt]
      · have h12 : d1 * d2 ≠ 0 := Int.mul_ne_zero hd1 hd2
        have hzAdd : mpolyExpAdd (List.replicate nv 0) (List.replicate nv 0) =
            List.replicate nv 0 := by
          have := mpolyExpAdd_zero_right (List.replicate nv 0)
          simpa using this
        simp [mpolyConst, hd1, hd2, h12, mpolyMul, hzAdd,
          mpolyCanon, mpolyInsertTerm, mpolyCoeffAt]

private theorem gbScale_mul_assoc (d1 d2 : Int) (p : FmpzMpoly) (hp : mpolyIsCanonical p) :
    gbScale d1 (gbScale d2 p) = gbScale (d1 * d2) p := by
  have hsc2 := mpolyScale_isCanonical d2 (canonLenOk hp)
  have hnvSc : (mpolyScale d2 p).nvars = p.nvars := rfl
  rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale, gbScale_eq_mpolyScale]
  rw [mpolyScale_eq_mul_const d1 (canonLenOk hsc2), hnvSc]
  rw [mpolyScale_eq_mul_const d2 (canonLenOk hp), mpolyScale_eq_mul_const (d1 * d2) (canonLenOk hp)]
  rw [← mpolyMul_assoc (canonLenOk (mpolyConst_isCanonical p.nvars d1))
    (canonLenOk (mpolyConst_isCanonical p.nvars d2)) (canonLenOk hp)
    ((gbConst_nvars p.nvars d1).trans (gbConst_nvars p.nvars d2).symm)
    (gbConst_nvars p.nvars d2)]
  rw [mpolyConst_mul_const p.nvars d1 d2]

private theorem gbScale_neg_one_eq_neg (p : FmpzMpoly) (hp : mpolyIsCanonical p) :
    gbScale (-1) p = mpolyNeg p := by
  rw [gbScale_eq_mpolyScale, mpolyScale_eq_mul_const (-1) (canonLenOk hp)]
  have hneg1 : mpolyConst p.nvars (-1) = mpolyNeg (mpolyOne p.nvars) := by
    apply mpolyIsCanonical_ext
    · exact mpolyConst_isCanonical _ _
    · exact mpolyNeg_isCanonical (canonLenOk (mpolyOne_isCanonical _))
    · exact gbConst_nvars p.nvars (-1)
    · intro e; simp [mpolyConst, mpolyNeg, mpolyOne, mpolyCanon, mpolyInsertTerm, mpolyCoeffAt]
  rw [hneg1, mpolyNeg_mul (canonLenOk (mpolyOne_isCanonical p.nvars)) (canonLenOk hp) rfl]
  rw [mpolyMul_comm (canonLenOk (mpolyOne_isCanonical p.nvars)) (canonLenOk hp) rfl,
    mpolyMul_one hp]

private theorem gbScale_gbLinearComb (d : Int) (nv : Nat) (qs gs : List FmpzMpoly)
    (hqs : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hgs : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    gbScale d (gbLinearComb nv qs gs) =
    gbLinearComb nv (qs.map (gbScale d)) gs := by
  induction qs generalizing gs with
  | nil =>
    cases gs <;> simp [gbLinearComb, gbScale_zero_eq]
  | cons q qs ih =>
    cases gs with
    | nil => simp [gbLinearComb, gbScale_zero_eq]
    | cons g gs =>
      have hq := hqs q (List.Mem.head _)
      have hg := hgs g (List.Mem.head _)
      have hqs' := fun q' h => hqs q' (List.Mem.tail _ h)
      have hgs' := fun g' h => hgs g' (List.Mem.tail _ h)
      have hlc := gbLinearComb_isCanonical nv qs gs hqs' hgs'
      have hmulC := mpolyMul_isCanonical (canonLenOk hq.2) (canonLenOk hg.2) (hq.1.trans hg.1.symm)
      rw [gbLinearComb_cons nv q g qs gs hq hg hqs' hgs']
      rw [gbScale_add_eq d (mpolyMul q g) (gbLinearComb nv qs gs) hmulC hlc.2
        (hq.1.trans hlc.1.symm)]
      rw [ih gs hqs' hgs']
      simp only [List.map_cons]
      have hsq : (gbScale d q).nvars = nv ∧ mpolyIsCanonical (gbScale d q) :=
        ⟨hq.1, gbScale_isCanonical d q hq.2⟩
      have hqsM : ∀ q' ∈ qs.map (gbScale d), q'.nvars = nv ∧ mpolyIsCanonical q' := by
        intro q' hmem
        rcases List.mem_map.mp hmem with ⟨q0, hq0, rfl⟩
        have h := hqs' q0 hq0
        exact ⟨h.1, gbScale_isCanonical d q0 h.2⟩
      rw [gbLinearComb_cons nv (gbScale d q) g (qs.map (gbScale d)) gs hsq hg hqsM hgs']
      congr 1
      rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale]
      rw [mpolyScale_eq_mul_const d (canonLenOk hmulC), mpolyScale_eq_mul_const d (canonLenOk hq.2)]
      rw [show (mpolyMul q g).nvars = q.nvars from rfl]
      exact (mpolyMul_assoc (canonLenOk (mpolyConst_isCanonical q.nvars d))
        (canonLenOk hq.2) (canonLenOk hg.2) (gbConst_nvars q.nvars d)
        (hq.1.trans hg.1.symm)).symm

private theorem gbLinearComb_zipWith_add (nv : Nat) (q1 q2 gs : List FmpzMpoly)
    (hlen1 : q1.length = gs.length) (hlen2 : q2.length = gs.length)
    (hq1 : ∀ q ∈ q1, q.nvars = nv ∧ mpolyIsCanonical q)
    (hq2 : ∀ q ∈ q2, q.nvars = nv ∧ mpolyIsCanonical q)
    (hgs : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    gbLinearComb nv (List.zipWith mpolyAdd q1 q2) gs =
    mpolyAdd (gbLinearComb nv q1 gs) (gbLinearComb nv q2 gs) := by
  induction gs generalizing q1 q2 with
  | nil =>
    cases q1 with
    | nil =>
      cases q2 with
      | nil => exact (mpolyAdd_zero (mpolyZero_isCanonical nv)).symm
      | cons _ _ => simp at hlen2
    | cons _ _ => simp at hlen1
  | cons g gs ih =>
    cases q1 with
    | nil => simp at hlen1
    | cons a as =>
      cases q2 with
      | nil => simp at hlen2
      | cons b bs =>
        have ha := hq1 a (List.Mem.head _)
        have hb := hq2 b (List.Mem.head _)
        have hg := hgs g (List.Mem.head _)
        have has := fun q h => hq1 q (List.Mem.tail _ h)
        have hbs := fun q h => hq2 q (List.Mem.tail _ h)
        have hgs' := fun g' h => hgs g' (List.Mem.tail _ h)
        have hab : (mpolyAdd a b).nvars = nv ∧ mpolyIsCanonical (mpolyAdd a b) :=
          ⟨ha.1, mpolyAdd_isCanonical (canonLenOk ha.2) (canonLenOk hb.2) (ha.1.trans hb.1.symm)⟩
        have hzw : ∀ q ∈ List.zipWith mpolyAdd as bs, q.nvars = nv ∧ mpolyIsCanonical q := by
          intro q hmem
          rcases mem_zipWith_ex mpolyAdd as bs hmem with ⟨x, y, hxy, rfl⟩
          have hx := has x (List.of_mem_zip hxy).1
          have hy := hbs y (List.of_mem_zip hxy).2
          exact ⟨hx.1, mpolyAdd_isCanonical (canonLenOk hx.2) (canonLenOk hy.2)
            (hx.1.trans hy.1.symm)⟩
        simp only [List.zipWith_cons_cons]
        rw [gbLinearComb_cons nv (mpolyAdd a b) g _ gs hab hg hzw hgs']
        rw [gbLinearComb_cons nv a g as gs ha hg has hgs']
        rw [gbLinearComb_cons nv b g bs gs hb hg hbs hgs']
        rw [ih as bs (Nat.succ.inj hlen1) (Nat.succ.inj hlen2) has hbs hgs']
        have hma := mpolyMul_isCanonical (canonLenOk ha.2) (canonLenOk hg.2) (ha.1.trans hg.1.symm)
        have hmb := mpolyMul_isCanonical (canonLenOk hb.2) (canonLenOk hg.2) (hb.1.trans hg.1.symm)
        have hl1 := gbLinearComb_isCanonical nv as gs has hgs'
        have hl2 := gbLinearComb_isCanonical nv bs gs hbs hgs'
        rw [mpolyAdd_mul (canonLenOk ha.2) (canonLenOk hb.2) (canonLenOk hg.2)
          (ha.1.trans hb.1.symm) (hb.1.trans hg.1.symm)]
        have h12 := mpolyAdd_isCanonical (canonLenOk hl1.2) (canonLenOk hl2.2)
          (hl1.1.trans hl2.1.symm)
        have hmb2 := mpolyAdd_isCanonical (canonLenOk hmb) (canonLenOk hl2.2)
          (hb.1.trans hl2.1.symm)
        rw [mpolyAdd_assoc (canonLenOk hma) (canonLenOk hmb) (canonLenOk h12)
          (ha.1.trans hb.1.symm) (hb.1.trans hl1.1.symm)]
        rw [← mpolyAdd_assoc (canonLenOk hmb) (canonLenOk hl1.2) (canonLenOk hl2.2)
          (hb.1.trans hl1.1.symm) (hl1.1.trans hl2.1.symm)]
        rw [mpolyAdd_comm (canonLenOk hmb) (canonLenOk hl1.2) (hb.1.trans hl1.1.symm)]
        rw [mpolyAdd_assoc (canonLenOk hl1.2) (canonLenOk hmb) (canonLenOk hl2.2)
          (hl1.1.trans hb.1.symm) (hb.1.trans hl2.1.symm)]
        rw [← mpolyAdd_assoc (canonLenOk hma) (canonLenOk hl1.2) (canonLenOk hmb2)
          (ha.1.trans hl1.1.symm) (hl1.1.trans hb.1.symm)]

theorem inIdealQ_sub (G : List FmpzMpoly) (f1 f2 : FmpzMpoly)
    (hf1 : mpolyIsCanonical f1) (hf2 : mpolyIsCanonical f2) (hnv : f1.nvars = f2.nvars)
    (hG : ∀ g ∈ G, g.nvars = f1.nvars ∧ mpolyIsCanonical g)
    (h1 : InIdealQ G f1) (h2 : InIdealQ G f2) :
    InIdealQ G (mpolySub f1 f2) := by
  obtain ⟨d1, q1, hd1, hlen1, hq1, heq1⟩ := h1
  obtain ⟨d2, q2, hd2, hlen2, hq2, heq2⟩ := h2
  have hq2' : ∀ q ∈ q2, q.nvars = f1.nvars ∧ mpolyIsCanonical q :=
    fun q hq => let h := hq2 q hq; ⟨h.1.trans hnv.symm, h.2⟩
  let q1' := q1.map (gbScale d2)
  let q2' := q2.map (fun q => mpolyNeg (gbScale d1 q))
  let qs := List.zipWith mpolyAdd q1' q2'
  have hq1' : ∀ q ∈ q1', q.nvars = f1.nvars ∧ mpolyIsCanonical q := by
    intro q hmem; rcases List.mem_map.mp hmem with ⟨q0, hq0, rfl⟩
    have h := hq1 q0 hq0; exact ⟨h.1, gbScale_isCanonical d2 q0 h.2⟩
  have hq2'' : ∀ q ∈ q2', q.nvars = f1.nvars ∧ mpolyIsCanonical q := by
    intro q hmem; rcases List.mem_map.mp hmem with ⟨q0, hq0, rfl⟩
    have h := hq2' q0 hq0
    exact ⟨h.1, mpolyNeg_isCanonical (canonLenOk (gbScale_isCanonical d1 q0 h.2))⟩
  have hqs : ∀ q ∈ qs, q.nvars = f1.nvars ∧ mpolyIsCanonical q := by
    intro q hmem; rcases mem_zipWith_ex mpolyAdd q1' q2' hmem with ⟨x, y, hxy, rfl⟩
    have hx := hq1' x (List.of_mem_zip hxy).1
    have hy := hq2'' y (List.of_mem_zip hxy).2
    exact ⟨hx.1, mpolyAdd_isCanonical (canonLenOk hx.2) (canonLenOk hy.2)
      (hx.1.trans hy.1.symm)⟩
  have hq2Neg : q2' = (q2.map (gbScale d1)).map (gbScale (-1)) := by
    simp only [q2', List.map_map]
    apply List.map_congr_left
    intro q0 hq0
    exact (gbScale_neg_one_eq_neg _ (gbScale_isCanonical d1 q0 (hq2' q0 hq0).2)).symm
  refine ⟨d2 * d1, qs, Int.mul_pos hd2 hd1, ?_, hqs, ?_⟩
  · simp [qs, q1', q2', hlen1, hlen2]
  · rw [gbScale_sub_eq (d2 * d1) f1 f2 hf1 hf2 hnv]
    rw [← gbScale_mul_assoc d2 d1 f1 hf1, Int.mul_comm d2 d1, ← gbScale_mul_assoc d1 d2 f2 hf2]
    rw [heq1, heq2, ← hnv]
    rw [gbScale_gbLinearComb d2 f1.nvars q1 G hq1 hG]
    rw [gbScale_gbLinearComb d1 f1.nvars q2 G hq2' hG]
    have hzip := gbLinearComb_zipWith_add f1.nvars q1' q2' G
      (by simp [q1', hlen1]) (by simp [q2', hlen2]) hq1' hq2'' hG
    rw [show (mpolySub f1 f2).nvars = f1.nvars from rfl, hzip]
    unfold mpolySub
    congr 1
    rw [hq2Neg]
    have hq2s : ∀ q ∈ q2.map (gbScale d1), q.nvars = f1.nvars ∧ mpolyIsCanonical q := by
      intro q hmem; rcases List.mem_map.mp hmem with ⟨q0, hq0, rfl⟩
      have h := hq2' q0 hq0; exact ⟨h.1, gbScale_isCanonical d1 q0 h.2⟩
    rw [← gbScale_gbLinearComb (-1) f1.nvars (q2.map (gbScale d1)) G hq2s hG]
    have hlc := (gbLinearComb_isCanonical f1.nvars (q2.map (gbScale d1)) G hq2s hG).2
    exact (gbScale_neg_one_eq_neg _ hlc).symm

/-- **Fundamental Theorem of Gröbner Bases (Ideal-Membership Completeness):**
If `G` is a Gröbner basis and `d · f = ∑ q_i g_i + r` is any reduced division-remainder modulo `G`,
then `f ∈ ⟨G⟩ ⊆ ℚ[x_0, …, x_{n-1}]` if and only if `r = 0`. -/
theorem groebner_ideal_mem_iff_rem_zero (G : List FmpzMpoly) (nv : Nat)
    (d : Int) (qs : List FmpzMpoly) (r f : FmpzMpoly)
    (hGB : IsGroebnerBasis G nv) (hfnv : f.nvars = nv) (hfC : mpolyIsCanonical f)
    (hDiv : mpolyDivremIdealQSpec d qs r f G) :
    InIdealQ G f ↔ r = mpolyZero nv := by
  have hG : ∀ g ∈ G, g.nvars = f.nvars ∧ mpolyIsCanonical g :=
    fun g hg => let h := hGB.1 g hg; ⟨h.1.trans hfnv.symm, h.2⟩
  constructor
  · intro hMem
    obtain ⟨hd, hlen, hrnv, hrC, hqs, hRed, heq⟩ := hDiv
    have hlc := gbLinearComb_isCanonical f.nvars qs G hqs hG
    have hDfMem : InIdealQ G (gbScale d f) := by
      obtain ⟨d0, q0, hd0, hlen0, hq0, heq0⟩ := hMem
      refine ⟨d0, q0.map (gbScale d), hd0, by simp [hlen0], ?_, ?_⟩
      · intro q hmem; rcases List.mem_map.mp hmem with ⟨q', hq', rfl⟩
        have h := hq0 q' hq'; exact ⟨h.1, gbScale_isCanonical d q' h.2⟩
      · rw [gbScale_mul_assoc d0 d f hfC, Int.mul_comm d0 d, ← gbScale_mul_assoc d d0 f hfC,
          heq0, show (gbScale d f).nvars = f.nvars from rfl,
          gbScale_gbLinearComb d f.nvars q0 G hq0 hG]
    have hLcMem : InIdealQ G (gbLinearComb f.nvars qs G) := by
      refine ⟨1, qs, by decide, hlen, ?_, ?_⟩
      · intro q hq; have h := hqs q hq; exact ⟨h.1.trans hlc.1.symm, h.2⟩
      · rw [hlc.1, gbScale_one_eq _ hlc.2]
    have hSubMem : InIdealQ G (mpolySub (gbScale d f) (gbLinearComb f.nvars qs G)) :=
      inIdealQ_sub G (gbScale d f) (gbLinearComb f.nvars qs G)
        (gbScale_isCanonical d f hfC) hlc.2 hlc.1.symm hG hDfMem hLcMem
    have hrEq : mpolySub (gbScale d f) (gbLinearComb f.nvars qs G) = r := by
      rw [heq, mpolyAdd_comm (canonLenOk hlc.2) (canonLenOk hrC) (hlc.1.trans hrnv.symm)]
      unfold mpolySub
      rw [mpolyAdd_assoc (canonLenOk hrC) (canonLenOk hlc.2)
        (canonLenOk (mpolyNeg_isCanonical (canonLenOk hlc.2)))
        (hrnv.trans hlc.1.symm) rfl]
      have hself : mpolyAdd (gbLinearComb f.nvars qs G) (mpolyNeg (gbLinearComb f.nvars qs G)) =
          mpolyZero (gbLinearComb f.nvars qs G).nvars :=
        mpolySub_self (canonLenOk hlc.2)
      rw [hself, hlc.1, ← hrnv, mpolyAdd_zero hrC]
    rw [hrEq] at hSubMem
    cases hrt : r.terms with
    | nil =>
      cases r with
      | mk rn rts =>
        simp only at hrnv hrt
        subst hrnv; subst hrt; subst hfnv; rfl
    | cons ltr rest =>
      have hhead : r.terms.head? = some ltr := by rw [hrt]; rfl
      obtain ⟨g, hgMem, ltg, hgHead, hdiv⟩ :=
        hGB.2 r (hrnv.trans hfnv) hrC hSubMem ltr hhead
      have hNotDiv := hRed ltr (by rw [hrt]; exact List.Mem.head _) g hgMem
      cases hgt : g.terms with
      | nil => rw [hgt] at hgHead; cases hgHead
      | cons ltg' _ =>
        rw [hgt] at hgHead hNotDiv
        have : ltg' = ltg := Option.some.inj hgHead
        rw [this] at hNotDiv
        exact absurd hdiv (by rw [hNotDiv]; decide)
  · intro hr
    subst hfnv
    rw [hr] at hDiv
    exact inIdealQ_of_divremIdealQ_zero d qs f G hG hDiv

/-! ## 5. Proof-Carrying Certificate Soundness (`IdealMemCert` & `NullstellensatzCert`) -/

/-- An `IdealMemCert` unconditionally certifies `InIdealQ G f` and zero-vanishing on `V(G)`. -/
theorem idealMemCert_sound (G : List FmpzMpoly) (f : FmpzMpoly) (c : IdealMemCert)
    (hCert : c.Valid G f) :
    InIdealQ G f ∧
    (∀ v : Nat → CComplex,
      (∀ g ∈ G, g.nvars = f.nvars ∧ mpolyIsCanonical g ∧ evalMpolyC g v = (0, 0)) →
      evalMpolyC f v = (0, 0)) := by
  have hMem : InIdealQ G f := ⟨c.scale, c.cofactors, hCert.1, hCert.2.1, hCert.2.2.1, hCert.2.2.2⟩
  exact ⟨hMem, fun v hG => evalMpolyC_eq_zero_of_inIdealQ G f v hG hMem⟩

private theorem evalMonomialCAux_liftExp (v v' : Nat → CComplex) (idx : Nat) (e : MpolyExp)
    (hAgree : ∀ k, k < e.length → v' (idx + k) = v (idx + k)) :
    evalMonomialCAux v' idx (mpolyLiftExp e) = evalMonomialCAux v idx e := by
  induction e generalizing idx with
  | nil =>
    simp [mpolyLiftExp, evalMonomialCAux, caComplexPow, cMul_one_pair]
  | cons a as ih =>
    simp only [mpolyLiftExp, List.cons_append, evalMonomialCAux]
    have h0 : v' idx = v idx := by
      have := hAgree 0 (Nat.zero_lt_succ _)
      simpa using this
    rw [h0]
    congr 1
    apply ih (idx + 1)
    intro k hk
    have := hAgree (k + 1) (Nat.succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

private theorem evalMpolyC_liftVar_terms (nv : Nat) (ts : List MpolyTerm) (v v' : Nat → CComplex)
    (hts : ∀ t ∈ ts, t.exp.length = nv) (hAgree : ∀ k, k < nv → v' k = v k) :
    evalMpolyTermsComplex (ts.map fun t => ⟨t.coeff, mpolyLiftExp t.exp⟩) v' =
    evalMpolyTermsComplex ts v := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, evalMpolyTermsComplex]
    have htLen : t.exp.length = nv := hts t (List.Mem.head _)
    have hmon : evalMonomialComplex (mpolyLiftExp t.exp) v' = evalMonomialComplex t.exp v := by
      unfold evalMonomialComplex
      rw [← evalMonomialCAux_eq_complex, ← evalMonomialCAux_eq_complex]
      apply evalMonomialCAux_liftExp v v' 0 t.exp
      intro k hk; simpa using hAgree k (htLen ▸ hk)
    rw [hmon, ih (fun t' ht' => hts t' (List.Mem.tail _ ht'))]

private theorem evalMpolyC_liftVar (p : FmpzMpoly) (v v' : Nat → CComplex)
    (hp : mpolyExpLenOk p) (hAgree : ∀ k, k < p.nvars → v' k = v k) :
    evalMpolyC (mpolyLiftVar p) v' = evalMpolyC p v := by
  rw [evalMpolyC_eq_evalMpolyComplex, evalMpolyC_eq_evalMpolyComplex]
  exact evalMpolyC_liftVar_terms p.nvars p.terms v v' hp hAgree

private theorem mpolyLiftVar_isCanonical (p : FmpzMpoly) (hp : mpolyIsCanonical p) :
    (mpolyLiftVar p).nvars = p.nvars + 1 ∧ mpolyIsCanonical (mpolyLiftVar p) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩
    have h0 := hp.1 t0 ht0
    exact ⟨h0.1, by simp [mpolyLiftVar, mpolyLiftExp, h0.2]⟩
  · have hcmp : ∀ a b : MpolyExp, a.length = b.length →
        mpolyExpCmp (mpolyLiftExp a) (mpolyLiftExp b) = mpolyExpCmp a b := by
      intro a b hlen
      induction a generalizing b with
      | nil => cases b with | nil => rfl | cons _ _ => simp at hlen
      | cons x xs ih =>
        cases b with
        | nil => simp at hlen
        | cons y ys =>
          simp only [mpolyLiftExp, List.cons_append, mpolyExpCmp]
          by_cases h1 : x < y
          · simp [h1]
          · by_cases h2 : y < x
            · simp [h1, h2]
            · simp only [h1, h2, ↓reduceIte]
              exact ih ys (Nat.succ.inj hlen)
    have hsort : ∀ ts : List MpolyTerm,
        (∀ t ∈ ts, t.exp.length = p.nvars) → mpolyTermsSorted ts →
        mpolyTermsSorted (ts.map fun t => ⟨t.coeff, mpolyLiftExp t.exp⟩) := by
      intro ts hlen hs
      induction ts with
      | nil => trivial
      | cons a rest ih =>
        cases rest with
        | nil => trivial
        | cons b rest' =>
          simp only [List.map_cons, mpolyTermsSorted] at hs ⊢
          have ha := hlen a (List.Mem.head _)
          have hb := hlen b (List.Mem.tail _ (List.Mem.head _))
          exact ⟨by rw [hcmp a.exp b.exp (ha.trans hb.symm)]; exact hs.1,
            ih (fun t ht => hlen t (List.Mem.tail _ ht)) hs.2⟩
    exact hsort p.terms (canonLenOk hp) hp.2

private theorem evalMpolyC_rabinowitsch (f : FmpzMpoly) (v v' : Nat → CComplex)
    (hf : mpolyIsCanonical f) (hAgree : ∀ k, k < f.nvars → v' k = v k) :
    evalMpolyC (mpolyRabinowitsch f) v' =
    CComplex.cSub (1, 0) (CComplex.cMul (v' f.nvars) (evalMpolyC f v)) := by
  unfold mpolyRabinowitsch
  rw [gbEvalMpolyC_sub, gbEvalMpolyC_one]
  congr 1
  have hlift := mpolyLiftVar_isCanonical f hf
  let yExp : MpolyExp := List.replicate f.nvars 0 ++ [1]
  have hyLen : yExp.length = (mpolyLiftVar f).nvars := by simp [yExp, hlift.1]
  have hyMon : evalMonomialCAux v' 0 yExp = v' f.nvars := by
    have haux : ∀ idx k, evalMonomialCAux v' idx (List.replicate k 0 ++ [1]) = v' (idx + k) := by
      intro idx k
      induction k generalizing idx with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, evalMonomialCAux, caComplexPow,
          Nat.add_zero]
        rw [one_cMul_pair, cMul_one_pair]
      | succ m ih =>
        simp only [List.replicate_succ, List.cons_append, evalMonomialCAux, caComplexPow]
        rw [one_cMul_pair, ih (idx + 1)]
        congr 1; omega
    simpa [yExp] using haux 0 f.nvars
  rw [gbMulTerm_eq_mpolyMulTerm,
    mpolyMulTerm_eq_mul 1 (canonLenOk hlift.2) hyLen]
  rw [gbEvalMpolyC_mul (mpolyLiftVar f) _ v'
    (canonLenOk hlift.2) (canonLenOk (mpolyMonomial_isCanonical 1 hyLen)) rfl]
  rw [evalMpolyC_liftVar f v v' (canonLenOk hf) hAgree, CComplex.cMul_comm]
  congr 1
  have h1ne : (1 : Int) ≠ 0 := by decide
  simp only [mpolyMonomial, h1ne, ↓reduceIte, evalMpolyC, List.foldl_cons, List.foldl_nil, hyMon]
  have h1r : CReal.ofRat ((1 : Int) : Rat) = 1 := CReal.ofRat_one
  rw [h1r, one_cMul_pair, zero_cAdd_pair]

/-- **Hilbert Nullstellensatz / Radical-Membership Certificate Soundness:**
If `c : NullstellensatzCert` witnesses `d · 1 = q_rab · (1 - x_n · f) + ∑ q_i · g_i` (`d > 0`),
then `f` vanishes at every complex common root `v` of `G`. -/
theorem nullstellensatzCert_sound (G : List FmpzMpoly) (f : FmpzMpoly) (c : NullstellensatzCert)
    (hf : mpolyIsCanonical f)
    (hCert : c.Valid G f)
    (v : Nat → CComplex)
    (hG : ∀ g ∈ G, g.nvars = f.nvars ∧ mpolyIsCanonical g ∧ evalMpolyC g v = (0, 0)) :
    evalMpolyC f v = (0, 0) := by
  refine Classical.byContradiction fun hne => ?_
  let v' : Nat → CComplex := fun k =>
    if k < f.nvars then v k else caComplexInv (evalMpolyC f v)
  have hAgree : ∀ k, k < f.nvars → v' k = v k := fun k hk => by simp [v', hk]
  have hvf : v' f.nvars = caComplexInv (evalMpolyC f v) := by
    simp [v', Nat.lt_irrefl]
  have hRabC : mpolyIsCanonical (mpolyRabinowitsch f) := by
    unfold mpolyRabinowitsch
    have hlift := mpolyLiftVar_isCanonical f hf
    have hyLen : (List.replicate f.nvars 0 ++ [1]).length = (mpolyLiftVar f).nvars := by
      simp [hlift.1]
    exact mpolySub_isCanonical (canonLenOk (mpolyOne_isCanonical _))
      (canonLenOk (gbMulTerm_isCanonical 1 _ _ hyLen hlift.2)) rfl
  have hRabZ : evalMpolyC (mpolyRabinowitsch f) v' = (0, 0) := by
    rw [evalMpolyC_rabinowitsch f v v' hf hAgree, hvf, cComplex_cInv_mul_self hne]
    simp only [CComplex.cSub, CReal.sub_self]
  have hG' : ∀ g ∈ (mpolyRabinowitsch f :: G.map mpolyLiftVar),
      g.nvars = f.nvars + 1 ∧ mpolyIsCanonical g ∧ evalMpolyC g v' = (0, 0) := by
    intro g hg
    cases hg with
    | head => exact ⟨rfl, hRabC, hRabZ⟩
    | tail _ hmem =>
      rcases List.mem_map.mp hmem with ⟨g0, hg0, rfl⟩
      have h0 := hG g0 hg0
      have hl := mpolyLiftVar_isCanonical g0 h0.2.1
      refine ⟨by rw [hl.1, h0.1], hl.2, ?_⟩
      rw [evalMpolyC_liftVar g0 v v' (canonLenOk h0.2.1)
        (fun k hk => hAgree k (h0.1 ▸ hk))]
      exact h0.2.2
  have hqs : ∀ q ∈ (c.qRab :: c.cofactors), q.nvars = f.nvars + 1 ∧ mpolyIsCanonical q := by
    intro q hq
    cases hq with
    | head => exact ⟨hCert.2.1, hCert.2.2.1⟩
    | tail _ hmem => exact hCert.2.2.2.2.1 q hmem
  have hZero : evalMpolyC (gbScale c.scale (mpolyOne (f.nvars + 1))) v' = (0, 0) := by
    rw [hCert.2.2.2.2.2]
    exact evalMpolyC_gbLinearComb_zero (f.nvars + 1) (c.qRab :: c.cofactors)
      (mpolyRabinowitsch f :: G.map mpolyLiftVar) v' hqs hG'
  rw [evalMpolyC_gbScale, gbEvalMpolyC_one, cMul_one_pair] at hZero
  have h1 : CReal.ofRat (c.scale : Rat) = 0 := congrArg Prod.fst hZero
  have h2 : (c.scale : Rat) = 0 := CReal.ofRat_inj.mp (h1.trans CReal.ofRat_zero.symm)
  have h3 : c.scale = 0 := by exact_mod_cast h2
  have h4 := hCert.1
  omega

#assert_std3 mpolyExpLcm_minimal
#assert_std3 mpolyExpDisjoint_lcm_eq_add
#assert_std3 MonomialOrder.cmp_swap
#assert_std3 evalMpolyC_eq_zero_of_inIdealQ
#assert_std3 evalMpolyC_eq_zero_iff_of_divremIdealQ
#assert_std3 caReduceQ_preserves_div
#assert_std3 evalMpoly_eq_zero_of_inIdealQ
#assert_std3 inIdealQ_sub
#assert_std3 groebner_ideal_mem_iff_rem_zero
#assert_std3 idealMemCert_sound
#assert_std3 nullstellensatzCert_sound

end

end LeanQbe.T.Examples.Flint.Proofs
