/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlgMath
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Mathematical Foundations for FLINT `fmpq_poly` (`Flint/Proofs/FmpqPolyMath.lean`)

Zero-Mathlib, `<= std3`, `0`-`sorry` rational polynomial algebra supporting `FmpqPolyCore` and
`FmpqPolyAlg`:
* Normalization, leading coefficient, and canonical cleared-denominator uniqueness
  (`fmpq_poly_canon_unique`).
* Exact `fmpq_poly_canonicalise`, `neg`, `make_monic`, `scale_frac`, `add`, `sub`, `mul`
  cleared-denominator identities over `Q[x]`.
* Scaled integer pseudo-division to exact Euclidean `qPolyDivremSpec` (`qPolyDivrem_of_scaled`).
* Euclidean GCD / Extended Euclidean Bézout + degree-bound invariants (`qPolyXgcd_step`,
  `qPolyXgcd_finish`), and modular inverse soundness (`qPolyInvmod_of_xgcd`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

/-! ## Private Pure-Kernel `Nat`, `Int`, `Rat`, `CComplex`, & `List` Micro-Kit -/

private theorem r_one_ne_zero : (1 : Rat) ≠ 0 :=
  fun h => Int.one_ne_zero (congrArg Rat.num h)

private theorem r_inv_ne_zero {a : Rat} (ha : a ≠ 0) : a⁻¹ ≠ 0 := fun h => by
  have h1 := Rat.mul_inv_cancel a ha
  rw [h, Rat.mul_zero] at h1
  exact r_one_ne_zero h1.symm

private theorem r_div_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  rw [Rat.div_def]
  exact fun h => (Rat.mul_eq_zero.mp h).elim ha (r_inv_ne_zero hb)

private theorem r_zero_div (a : Rat) : (0 : Rat) / a = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

private theorem r_neg_div (a b : Rat) : -a / b = -(a / b) := by
  rw [Rat.div_def, Rat.div_def, Rat.neg_mul]

private theorem r_inv_neg (a : Rat) : (-a)⁻¹ = -a⁻¹ := by
  by_cases ha : a = 0
  · subst ha; rw [Rat.neg_zero, Rat.inv_zero, Rat.neg_zero]
  · exact Rat.inv_eq_of_mul_eq_one (by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_inv_cancel a ha])

private theorem r_neg_div_neg (a b : Rat) : -a / -b = a / b := by
  rw [Rat.div_def, Rat.div_def, r_inv_neg, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

private theorem r_mul_swap2 (a b c d : Rat) : a * b * (c * d) = a * c * (b * d) := by
  rw [Rat.mul_assoc, ← Rat.mul_assoc b, Rat.mul_comm b c, Rat.mul_assoc, ← Rat.mul_assoc]

private theorem r_mul_div_mul (a b c d : Rat) : (a * b) / (c * d) = (a / c) * (b / d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.mul_comm d⁻¹ c⁻¹]
  exact r_mul_swap2 a b c⁻¹ d⁻¹

private theorem r_div_eq_inv_div_mul {c lc d : Rat} (hd : d ≠ 0) :
    c / lc = (1 : Rat) / (lc / d) * (c / d) := by
  rw [Rat.div_def, Rat.div_def (1 : Rat), Rat.one_mul, Rat.div_def lc, Rat.inv_mul_rev,
    Rat.inv_inv, Rat.div_def c, Rat.mul_comm d lc⁻¹, r_mul_swap2, Rat.mul_comm lc⁻¹ c,
    Rat.mul_inv_cancel _ hd, Rat.mul_one]

private theorem r_add_frac {a b da db da' db' nd : Rat}
    (hda' : da' ≠ 0) (hdb' : db' ≠ 0) (hA : nd = da * db') (hB : nd = db * da') :
    (a * db' + b * da') / nd = a / da + b / db := by
  rw [Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def]
  congr 1
  · rw [hA, r_mul_div_mul, Rat.div_def db', Rat.mul_inv_cancel _ hdb', Rat.mul_one]
  · rw [hB, r_mul_div_mul, Rat.div_def da', Rat.mul_inv_cancel _ hda', Rat.mul_one]

private theorem r_div_eq_div_iff {a b c d : Rat} (hc : c ≠ 0) (hd : d ≠ 0) :
    a / c = b / d ↔ a * d = b * c := by
  constructor
  · intro h
    have h1 := congrArg (· * (c * d)) h
    rw [Rat.div_def, Rat.div_def, Rat.mul_comm c d, r_mul_swap2 a c⁻¹ d c,
      Rat.inv_mul_cancel _ hc, Rat.mul_one, Rat.mul_comm d c, r_mul_swap2 b d⁻¹ c d,
      Rat.inv_mul_cancel _ hd, Rat.mul_one] at h1
    exact h1
  · intro h
    have h1 := congrArg (· * (c⁻¹ * d⁻¹)) h
    rw [r_mul_swap2 a d c⁻¹ d⁻¹, Rat.mul_inv_cancel _ hd, Rat.mul_one,
      Rat.mul_comm c⁻¹ d⁻¹, r_mul_swap2 b c d⁻¹ c⁻¹, Rat.mul_inv_cancel _ hc, Rat.mul_one] at h1
    exact h1

private theorem cc_add_comm (a b : CComplex) : a + b = b + a := CComplex.cAdd_comm a b
private theorem cc_add_assoc (a b c : CComplex) : (a + b) + c = a + (b + c) :=
  CComplex.cAdd_assoc a b c
private theorem cc_add_zero (a : CComplex) : a + 0 = a := CComplex.cAdd_zero a
private theorem cc_zero_add (a : CComplex) : 0 + a = a := CComplex.zero_cAdd a
private theorem cc_add_neg (a : CComplex) : a + -a = 0 := CComplex.cAdd_cNeg a
private theorem cc_sub_eq (a b : CComplex) : a - b = a + -b := CComplex.cSub_eq_cAdd_cNeg a b
private theorem cc_neg_add (a b : CComplex) : -(a + b) = -a + -b :=
  Prod.ext (CReal.neg_add a.1 b.1) (CReal.neg_add a.2 b.2)
private theorem cc_mul_comm (a b : CComplex) : a * b = b * a := CComplex.cMul_comm a b
private theorem cc_mul_assoc (a b c : CComplex) : (a * b) * c = a * (b * c) :=
  CComplex.cMul_assoc a b c
private theorem cc_one_mul (a : CComplex) : 1 * a = a := CComplex.one_cMul a
private theorem cc_mul_one (a : CComplex) : a * 1 = a := CComplex.cMul_one a
private theorem cc_zero_mul (a : CComplex) : 0 * a = 0 := CComplex.zero_cMul a
private theorem cc_mul_zero (a : CComplex) : a * 0 = 0 := CComplex.cMul_zero a
private theorem cc_mul_add (a b c : CComplex) : a * (b + c) = a * b + a * c :=
  CComplex.cMul_cAdd a b c
private theorem cc_add_mul (a b c : CComplex) : (a + b) * c = a * c + b * c :=
  CComplex.cAdd_cMul a b c
private theorem cc_sub_mul (a b c : CComplex) : (a - b) * c = a * c - b * c :=
  CComplex.cSub_cMul a b c
private theorem cc_neg_mul (a b : CComplex) : -a * b = -(a * b) := CComplex.cNeg_cMul a b

private theorem cc_add_swap2 (a b c d : CComplex) : a + b + (c + d) = a + c + (b + d) := by
  rw [cc_add_assoc, ← cc_add_assoc b, cc_add_comm b c, cc_add_assoc, ← cc_add_assoc]

private theorem cc_mul_swap2 (a b c d : CComplex) : a * b * (c * d) = a * c * (b * d) := by
  rw [cc_mul_assoc, ← cc_mul_assoc b, cc_mul_comm b c, cc_mul_assoc, ← cc_mul_assoc]

private theorem cc_add_sub_cancel_left (a b : CComplex) : (a + b) - a = b := by
  rw [cc_sub_eq, cc_add_comm a b, cc_add_assoc, cc_add_neg, cc_add_zero]

private theorem cc_add_sub_cancel_right (a b : CComplex) : (a + b) - b = a := by
  rw [cc_sub_eq, cc_add_assoc, cc_add_neg, cc_add_zero]

private theorem evQ_add (a b : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyAdd a b) z = evalQPolyComplex a z + evalQPolyComplex b z :=
  evalQPolyComplex_add a b z

private theorem evQ_sub (a b : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolySub a b) z = evalQPolyComplex a z - evalQPolyComplex b z :=
  evalQPolyComplex_sub a b z

private theorem evQ_mul (a b : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyMul a b) z = evalQPolyComplex a z * evalQPolyComplex b z :=
  evalQPolyComplex_mul a b z

private theorem evQ_scale (c : Rat) (p : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyScale c p) z = CComplex.ofRat c * evalQPolyComplex p z :=
  evalQPolyComplex_scale c p z

private theorem evQ_neg (p : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyNeg p) z = -evalQPolyComplex p z :=
  evalQPolyComplex_neg p z

private theorem list_map_getD {α β : Type} (f : α → β) (d1 : α) (d2 : β)
    (hf : f d1 = d2) (l : List α) (i : Nat) :
    (l.map f).getD i d2 = f (l.getD i d1) := by
  induction l generalizing i with
  | nil => exact hf.symm
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

private theorem list_len_pos {α : Type} {l : List α} (hne : l ≠ []) : 1 ≤ l.length := by
  cases l with
  | nil => exact absurd rfl hne
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

private theorem list_last_idx {α : Type} {l : List α} (hne : l ≠ []) : l.length - 1 < l.length :=
  Nat.sub_lt (list_len_pos hne) Nat.zero_lt_one

private theorem int_natCast_ne_zero {n : Nat} (h : 0 < n) : (n : Int) ≠ 0 :=
  Int.natCast_ne_zero.mpr (Nat.ne_of_gt h)

private theorem nat_le_sub_of_add_sub_one_le {a b k i : Nat}
    (hi : i < a) (hk : a + b - 1 ≤ k) : b ≤ k - i := by
  apply Nat.le_sub_of_add_le
  have h1 : b + i + 1 ≤ a + b := by
    rw [Nat.add_assoc, Nat.add_comm b (i + 1)]
    exact Nat.add_le_add_right hi b
  have h2 := Nat.sub_le_sub_right h1 1
  rw [Nat.add_sub_cancel] at h2
  exact Nat.le_trans h2 hk

public section

/-! ## 0. Small `Rat` / `Int` / `CComplex` Helpers (Zero-Mathlib) -/

theorem rat_intCast_natCast (n : Nat) : ((n : Int) : Rat) = ((n : Nat) : Rat) := rfl

theorem rat_intCast_inj {a b : Int} (h : (a : Rat) = (b : Rat)) : a = b :=
  Rat.intCast_inj.mp h

theorem rat_natCast_inj {a b : Nat} (h : ((a : Nat) : Rat) = ((b : Nat) : Rat)) : a = b :=
  Rat.natCast_inj.mp h

theorem rat_intCast_ne_zero {a : Int} (ha : a ≠ 0) : (a : Rat) ≠ 0 :=
  fun h => ha (rat_intCast_inj h)

theorem rat_natCast_ne_zero {a : Nat} (ha : a ≠ 0) : ((a : Nat) : Rat) ≠ 0 :=
  fun h => ha (rat_natCast_inj h)

theorem rat_cast_div_ne_zero {c den : Int} (hc : c ≠ 0) (hd : den ≠ 0) :
    ((c : Rat) / (den : Rat)) ≠ 0 :=
  r_div_ne_zero (rat_intCast_ne_zero hc) (rat_intCast_ne_zero hd)

theorem rat_div_eq_iff_int_mul {a b : Int} {d1 d2 : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2) :
    ((a : Rat) / ((d1 : Nat) : Rat) = (b : Rat) / ((d2 : Nat) : Rat)) ↔
      a * (d2 : Int) = b * (d1 : Int) := by
  rw [r_div_eq_div_iff (rat_natCast_ne_zero (Nat.ne_of_gt hd1))
      (rat_natCast_ne_zero (Nat.ne_of_gt hd2)),
    ← rat_intCast_natCast d2, ← rat_intCast_natCast d1,
    ← Rat.intCast_mul, ← Rat.intCast_mul, Rat.intCast_inj]

theorem cComplex_ofRat_mul' (a b : Rat) :
    CComplex.ofRat a * CComplex.ofRat b = CComplex.ofRat (a * b) :=
  (CComplex.ofRat_mul a b).symm

theorem cComplex_ofRat_inv_mul {c : Rat} (hc : c ≠ 0) :
    CComplex.ofRat ((1 : Rat) / c) * CComplex.ofRat c = 1 := by
  rw [cComplex_ofRat_mul', Rat.div_mul_cancel hc]; rfl

theorem evalQPolyComplex_nil (z : CComplex) : evalQPolyComplex [] z = 0 := rfl

theorem evalQPolyComplex_singleton (c : Rat) (z : CComplex) :
    evalQPolyComplex [c] z = CComplex.ofRat c := by
  simp only [evalQPolyComplex, List.map_cons, List.map_nil, evalComplexPoly]
  change CComplex.ofRat c + z * 0 = CComplex.ofRat c
  rw [cc_mul_zero, cc_add_zero]

theorem cAdd_eq (a b : CComplex) : a.cAdd b = a + b := rfl
theorem cSub_eq (a b : CComplex) : a.cSub b = a - b := rfl
theorem cMul_eq (a b : CComplex) : a.cMul b = a * b := rfl

theorem evalQPolyComplex_one (z : CComplex) : evalQPolyComplex qPolyOne z = 1 :=
  evalQPolyComplex_singleton 1 z

theorem zPolyIsNormal_add (a b : FmpzPoly) : zPolyIsNormal (zPolyAdd a b) :=
  zPolyIsNormal_normalise _

theorem zPolyIsNormal_sub (a b : FmpzPoly) : zPolyIsNormal (zPolySub a b) :=
  zPolyIsNormal_normalise _

theorem zPolyIsNormal_mul (a b : FmpzPoly) : zPolyIsNormal (zPolyMul a b) :=
  zPolyIsNormal_normalise _

theorem zPolyIsNormal_scale (c : Int) (p : FmpzPoly) : zPolyIsNormal (zPolyScale c p) :=
  zPolyIsNormal_normalise _

theorem qPolyIsNormal_nil : qPolyIsNormal [] := rfl

theorem qPolyIsNormal_one : qPolyIsNormal qPolyOne := by
  unfold qPolyIsNormal qPolyOne qPolyNormalise
  simp only [qPolyNormalise, r_one_ne_zero, ↓reduceIte]

theorem zPoly_eq_of_normal_getD {a b : FmpzPoly} (ha : zPolyIsNormal a) (hb : zPolyIsNormal b)
    (h : ∀ i, a.getD i 0 = b.getD i 0) : a = b := by
  rw [ha, hb]; exact zPolyNormalise_eq_of_getD h

theorem zPoly_eq_of_normal_evalC {a b : FmpzPoly} (ha : zPolyIsNormal a) (hb : zPolyIsNormal b)
    (h : ∀ z : CComplex, evalZPolyComplex a z = evalZPolyComplex b z) : a = b := by
  rw [ha, hb]; exact zPolyNormalise_eq_of_eval_complex h

/-! ## 1. `qPolyNormalise`, `qPolyIsNormal`, `qPolyLead`, & `qPolyOfZPoly` Basics -/

theorem qPolyNormalise_getD (p : FmpqPoly) (i : Nat) :
    (qPolyNormalise p).getD i 0 = p.getD i 0 := by
  induction p generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [qPolyNormalise]
    cases hq : qPolyNormalise cs with
    | nil =>
      by_cases hc : c = 0
      · subst hc; simp only [↓reduceIte]
        cases i with
        | zero => rfl
        | succ j => have := ih j; rw [hq] at this; exact this
      · simp only [hc, ↓reduceIte]
        cases i with
        | zero => rfl
        | succ j => have := ih j; rw [hq] at this; exact this
    | cons d ds =>
      cases i with
      | zero => rfl
      | succ j => have := ih j; rw [hq] at this; exact this

theorem qPolyNormalise_idemp (p : FmpqPoly) :
    qPolyNormalise (qPolyNormalise p) = qPolyNormalise p :=
  qPolyNormalise_eq_of_getD (qPolyNormalise_getD p)

theorem qPolyIsNormal_normalise (p : FmpqPoly) : qPolyIsNormal (qPolyNormalise p) :=
  (qPolyNormalise_idemp p).symm

theorem qPolyIsNormal_add (a b : FmpqPoly) : qPolyIsNormal (qPolyAdd a b) :=
  qPolyIsNormal_normalise _

theorem qPolyIsNormal_sub (a b : FmpqPoly) : qPolyIsNormal (qPolySub a b) :=
  qPolyIsNormal_normalise _

theorem qPolyIsNormal_mul (a b : FmpqPoly) : qPolyIsNormal (qPolyMul a b) :=
  qPolyIsNormal_normalise _

theorem qPolyIsNormal_scale (c : Rat) (p : FmpqPoly) : qPolyIsNormal (qPolyScale c p) :=
  qPolyIsNormal_normalise _

theorem qPolyIsNormal_neg (p : FmpqPoly) : qPolyIsNormal (qPolyNeg p) :=
  qPolyIsNormal_normalise _

theorem qPolyNormalise_length_le (p : FmpqPoly) : (qPolyNormalise p).length ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    simp only [qPolyNormalise]
    cases hq : qPolyNormalise cs with
    | nil =>
      by_cases hc : c = 0
      · simp only [hc, ↓reduceIte, List.length_nil]; exact Nat.zero_le _
      · simp only [hc, ↓reduceIte, List.length_cons, List.length_nil]
        exact Nat.succ_le_succ (Nat.zero_le _)
    | cons d ds =>
      rw [hq] at ih
      simp only [List.length_cons] at ih ⊢
      exact Nat.succ_le_succ ih

theorem qPolyIsNormal_last_ne_zero {p : FmpqPoly} (hn : qPolyIsNormal p) (hne : p ≠ []) :
    p.getD (p.length - 1) 0 ≠ 0 := by
  induction p with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    cases cs with
    | nil =>
      intro hc; subst hc
      simp only [qPolyIsNormal, qPolyNormalise, ↓reduceIte] at hn
      exact List.cons_ne_nil _ _ hn
    | cons d ds =>
      have hncs : qPolyIsNormal (d :: ds) := by
        unfold qPolyIsNormal qPolyNormalise at hn ⊢
        cases hq : qPolyNormalise (d :: ds) with
        | nil =>
          rw [hq] at hn
          by_cases hc : c = 0
          · simp only [hc, ↓reduceIte] at hn; exact absurd hn (List.cons_ne_nil _ _)
          · simp only [hc, ↓reduceIte] at hn
            exact absurd (List.cons.inj hn).2 (List.cons_ne_nil _ _)
        | cons u us => rw [hq] at hn; exact (List.cons.inj hn).2.trans hq.symm
      exact ih hncs (List.cons_ne_nil _ _)

theorem qPolyIsNormal_of_last_ne_zero {p : FmpqPoly}
    (h : p ≠ [] → p.getD (p.length - 1) 0 ≠ 0) : qPolyIsNormal p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil =>
      have hc : c ≠ 0 := h (List.cons_ne_nil _ _)
      simp only [qPolyIsNormal, qPolyNormalise, hc, ↓reduceIte]
    | cons d ds =>
      have hcs : qPolyIsNormal (d :: ds) := ih fun _ => h (List.cons_ne_nil _ _)
      unfold qPolyIsNormal qPolyNormalise
      rw [← hcs]

theorem qPoly_eq_of_normal_getD {a b : FmpqPoly} (ha : qPolyIsNormal a) (hb : qPolyIsNormal b)
    (h : ∀ i, a.getD i 0 = b.getD i 0) : a = b := by
  rw [ha, hb]; exact qPolyNormalise_eq_of_getD h

theorem qPoly_eq_of_normal_evalC {a b : FmpqPoly} (ha : qPolyIsNormal a) (hb : qPolyIsNormal b)
    (h : ∀ z : CComplex, evalQPolyComplex a z = evalQPolyComplex b z) : a = b := by
  rw [ha, hb]; exact qPoly_normalise_eq_of_eval_complex h

theorem qPolyLead_eq_getD {p : FmpqPoly} (hn : qPolyIsNormal p) (hne : p ≠ []) :
    qPolyLead p = p.getD (p.length - 1) 0 := by
  unfold qPolyLead; rw [← hn]; exact polyLastD_eq_getD p 0 hne

theorem qPolyLead_ne_zero {p : FmpqPoly} (hn : qPolyIsNormal p) (hne : p ≠ []) :
    qPolyLead p ≠ 0 := by
  rw [qPolyLead_eq_getD hn hne]; exact qPolyIsNormal_last_ne_zero hn hne

theorem qPolyLead_normalise (p : FmpqPoly) : qPolyLead (qPolyNormalise p) = qPolyLead p := by
  unfold qPolyLead; rw [qPolyNormalise_idemp]

theorem qPolyDivMap_getD (cs : FmpzPoly) (den : Int) (i : Nat) :
    (cs.map fun c : Int => (c : Rat) / (den : Rat)).getD i 0 =
      (cs.getD i 0 : Rat) / (den : Rat) :=
  list_map_getD (fun c : Int => (c : Rat) / (den : Rat)) 0 0 (r_zero_div _) cs i

theorem qPolyDivMap_normal {cs : FmpzPoly} {den : Int} (hn : zPolyIsNormal cs) (hd : den ≠ 0) :
    qPolyIsNormal (cs.map fun c : Int => (c : Rat) / (den : Rat)) := by
  apply qPolyIsNormal_of_last_ne_zero
  intro hne
  have hcsNe : cs ≠ [] := fun h => hne (h ▸ rfl)
  simp only [List.length_map, qPolyDivMap_getD]
  exact rat_cast_div_ne_zero (zPolyIsNormal_last_ne_zero hn hcsNe) hd

theorem qPolyOfZPoly_eq_map {cs : FmpzPoly} {den : Nat} (hn : zPolyIsNormal cs) (hd : 0 < den) :
    qPolyOfZPoly cs den = cs.map fun c : Int => (c : Rat) / ((den : Nat) : Rat) :=
  (qPolyDivMap_normal hn (int_natCast_ne_zero hd)).symm

theorem qPolyOfZPoly_length {cs : FmpzPoly} {den : Nat} (hn : zPolyIsNormal cs) (hd : 0 < den) :
    (qPolyOfZPoly cs den).length = cs.length := by
  rw [qPolyOfZPoly_eq_map hn hd, List.length_map]

theorem qPolyOfZPoly_getD (cs : FmpzPoly) (den : Nat) (i : Nat) :
    (qPolyOfZPoly cs den).getD i 0 = (cs.getD i 0 : Rat) / ((den : Nat) : Rat) := by
  unfold qPolyOfZPoly
  rw [qPolyNormalise_getD]
  exact qPolyDivMap_getD cs (den : Int) i

theorem qPolyOfZPoly_isNormal (cs : FmpzPoly) (den : Nat) :
    qPolyIsNormal (qPolyOfZPoly cs den) :=
  qPolyIsNormal_normalise _

theorem qPolyOfZPoly_eq_nil_iff {cs : FmpzPoly} {den : Nat} (hn : zPolyIsNormal cs) (hd : 0 < den) :
    qPolyOfZPoly cs den = [] ↔ cs = [] := by
  rw [qPolyOfZPoly_eq_map hn hd, List.map_eq_nil_iff]

theorem qPolyOfZPoly_zero : qPolyOfZPoly [] 1 = qPolyZero := rfl

theorem qPolyOfZPoly_one : qPolyOfZPoly [1] 1 = qPolyOne := by
  apply qPoly_eq_of_normal_getD (qPolyOfZPoly_isNormal [1] 1) qPolyIsNormal_one
  intro i
  rw [qPolyOfZPoly_getD]
  cases i with
  | zero => exact r_div_one 1
  | succ _ => exact r_zero_div 1

private theorem qPolyMakeMonic_eq_scale {a : FmpqPoly} (hn : qPolyIsNormal a) (hne : a ≠ []) :
    qPolyMakeMonic a = qPolyScale ((1 : Rat) / qPolyLead a) a := by
  unfold qPolyMakeMonic; rw [← hn]
  cases a with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private theorem qPolyMul_nil_right (a : FmpqPoly) : qPolyMul a [] = [] :=
  qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil fun z => by
    rw [evQ_mul, evalQPolyComplex_nil]; exact cc_mul_zero _

/-! ## 2. Content Divisibility & Canonical Representation Uniqueness -/

theorem nat_gcd_foldl_mul (d : Nat) (cs : FmpzPoly) :
    ∀ acc : Nat,
      (cs.map (· * (d : Int))).foldl (fun g c => Nat.gcd g c.natAbs) (acc * d) =
        (cs.foldl (fun g c => Nat.gcd g c.natAbs) acc) * d := by
  induction cs with
  | nil => intro acc; rfl
  | cons c rest ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons]
    have habs : (c * (d : Int)).natAbs = c.natAbs * d := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hmul : Nat.gcd (acc * d) (c.natAbs * d) = Nat.gcd acc c.natAbs * d :=
      Nat.gcd_mul_right acc d c.natAbs
    rw [habs, hmul]
    exact ih (Nat.gcd acc c.natAbs)

theorem zPolyContent_map_mul_nat (cs : FmpzPoly) (d : Nat) :
    zPolyContent (cs.map (· * (d : Int))) = zPolyContent cs * d := by
  unfold zPolyContent
  have h := nat_gcd_foldl_mul d cs 0
  rwa [Nat.zero_mul] at h

theorem dvd_zPolyContent_of_forall {d : Nat} {cs : FmpzPoly}
    (h : ∀ c ∈ cs, d ∣ c.natAbs) : d ∣ zPolyContent cs := by
  unfold zPolyContent
  suffices ∀ acc, d ∣ acc → d ∣ cs.foldl (fun g c => Nat.gcd g c.natAbs) acc by
    exact this 0 (Nat.dvd_zero d)
  induction cs with
  | nil => intro acc hacc; exact hacc
  | cons c rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact Nat.dvd_gcd hacc (h c (List.mem_cons_self ..))

theorem zPolyContent_dvd_mem {cs : FmpzPoly} :
    ∀ {c : Int}, c ∈ cs → zPolyContent cs ∣ c.natAbs := by
  unfold zPolyContent
  suffices ∀ acc (l : FmpzPoly), ∀ c ∈ l,
      l.foldl (fun g x => Nat.gcd g x.natAbs) acc ∣ c.natAbs ∧
      l.foldl (fun g x => Nat.gcd g x.natAbs) acc ∣ acc by
    intro c hc; exact (this 0 cs c hc).1
  intro acc l
  induction l generalizing acc with
  | nil => intro c hc; cases hc
  | cons a rest ih =>
    intro c hc
    simp only [List.foldl_cons]
    have hfold : ∀ x, (rest.foldl (fun g y => Nat.gcd g y.natAbs) x) ∣ x := by
      clear ih hc c a acc
      induction rest with
      | nil => intro x; exact Nat.dvd_refl x
      | cons b bs ihb =>
        intro x; simp only [List.foldl_cons]
        exact Nat.dvd_trans (ihb _) (Nat.gcd_dvd_left _ _)
    rcases List.mem_cons.mp hc with rfl | hmem
    · constructor
      · exact Nat.dvd_trans (hfold _) (Nat.gcd_dvd_right _ _)
      · exact Nat.dvd_trans (hfold _) (Nat.gcd_dvd_left _ _)
    · obtain ⟨h1, h2⟩ := ih (Nat.gcd acc a.natAbs) c hmem
      exact ⟨h1, Nat.dvd_trans h2 (Nat.gcd_dvd_left _ _)⟩

theorem zPolyContent_foldl_gcd (d : Nat) (cs : FmpzPoly) :
    cs.foldl (fun g c => Nat.gcd g c.natAbs) d = Nat.gcd (zPolyContent cs) d := by
  unfold zPolyContent
  suffices ∀ (l : FmpzPoly) (a b : Nat),
      l.foldl (fun g c => Nat.gcd g c.natAbs) (Nat.gcd a b) =
        Nat.gcd (l.foldl (fun g c => Nat.gcd g c.natAbs) a) b by
    have h := this cs 0 d
    rwa [Nat.gcd_zero_left] at h
  intro l
  induction l with
  | nil => intro a b; rfl
  | cons c rest ih =>
    intro a b
    simp only [List.foldl_cons]
    have hcomm : Nat.gcd (Nat.gcd a b) c.natAbs = Nat.gcd (Nat.gcd a c.natAbs) b := by
      rw [Nat.gcd_assoc, Nat.gcd_comm b c.natAbs, ← Nat.gcd_assoc]
    rw [hcomm, ih]

/-- Canonical cleared-denominator representation of an `FmpqPoly` is unique (`fmpq_poly_equal`). -/
theorem fmpq_poly_canon_unique {cs1 cs2 : FmpzPoly} {d1 d2 : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hn1 : zPolyIsNormal cs1) (hn2 : zPolyIsNormal cs2)
    (hz1 : cs1 = [] → d1 = 1) (hz2 : cs2 = [] → d2 = 1)
    (hg1 : cs1 ≠ [] → Nat.gcd (zPolyContent cs1) d1 = 1)
    (hg2 : cs2 ≠ [] → Nat.gcd (zPolyContent cs2) d2 = 1)
    (heq : qPolyOfZPoly cs1 d1 = qPolyOfZPoly cs2 d2) :
    cs1 = cs2 ∧ d1 = d2 := by
  by_cases h1 : cs1 = []
  · subst h1
    have h0 : qPolyOfZPoly [] d1 = [] := rfl
    have h2 : cs2 = [] := (qPolyOfZPoly_eq_nil_iff hn2 hd2).mp (heq.symm.trans h0)
    exact ⟨h2.symm, (hz1 rfl).trans (hz2 h2).symm⟩
  · have h2 : cs2 ≠ [] := by
      intro hc; subst hc
      have h0 : qPolyOfZPoly [] d2 = [] := rfl
      exact h1 ((qPolyOfZPoly_eq_nil_iff hn1 hd1).mp (heq.trans h0))
    have hlen : cs1.length = cs2.length := by
      have := congrArg List.length heq
      rwa [qPolyOfZPoly_length hn1 hd1, qPolyOfZPoly_length hn2 hd2] at this
    have hmul : ∀ i, cs1.getD i 0 * (d2 : Int) = cs2.getD i 0 * (d1 : Int) := by
      intro i
      have hi := congrArg (fun p => p.getD i 0) heq
      rw [qPolyOfZPoly_getD, qPolyOfZPoly_getD] at hi
      exact (rat_div_eq_iff_int_mul hd1 hd2).mp hi
    have hd1_dvd_d2 : d1 ∣ d2 := by
      have hdvd_map : d1 ∣ zPolyContent (cs1.map (· * (d2 : Int))) := by
        apply dvd_zPolyContent_of_forall
        intro x hx
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
        rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
        have hmi := hmul i
        rw [list_getD_lt hi] at hmi
        have habs : (cs1[i] * (d2 : Int)).natAbs = (cs2.getD i 0).natAbs * d1 := by
          rw [hmi, Int.natAbs_mul, Int.natAbs_natCast]
        rw [habs]; exact Nat.dvd_mul_left d1 _
      rw [zPolyContent_map_mul_nat] at hdvd_map
      exact (Nat.Coprime.symm (hg1 h1)).dvd_of_dvd_mul_left hdvd_map
    have hd2_dvd_d1 : d2 ∣ d1 := by
      have hdvd_map : d2 ∣ zPolyContent (cs2.map (· * (d1 : Int))) := by
        apply dvd_zPolyContent_of_forall
        intro x hx
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
        rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
        have hmi := (hmul i).symm
        rw [list_getD_lt hi] at hmi
        have habs : (cs2[i] * (d1 : Int)).natAbs = (cs1.getD i 0).natAbs * d2 := by
          rw [hmi, Int.natAbs_mul, Int.natAbs_natCast]
        rw [habs]; exact Nat.dvd_mul_left d2 _
      rw [zPolyContent_map_mul_nat] at hdvd_map
      exact (Nat.Coprime.symm (hg2 h2)).dvd_of_dvd_mul_left hdvd_map
    have hdEq : d1 = d2 := Nat.dvd_antisymm hd1_dvd_d2 hd2_dvd_d1
    refine ⟨?_, hdEq⟩
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have hmi := hmul i
    rw [hdEq, list_getD_lt hi1, list_getD_lt hi2] at hmi
    exact Int.eq_of_mul_eq_mul_right (int_natCast_ne_zero hd2) hmi

/-! ## 3. Canonicalisation, Negation, Monic Scaling, & Fraction Scaling -/

theorem int_ediv_exact_nat {c : Int} {g : Nat} (hg : 0 < g) (hdvd : g ∣ c.natAbs) :
    c.ediv (g : Int) * (g : Int) = c := by
  have hdvdI : (g : Int) ∣ c := Int.ofNat_dvd_left.mpr hdvd
  rcases hdvdI with ⟨k, rfl⟩
  have h1 : ((g : Int) * k).ediv (g : Int) = k :=
    Int.mul_ediv_cancel_left k (int_natCast_ne_zero hg)
  rw [h1, Int.mul_comm]

theorem zPolyContent_div_exact {cs : FmpzPoly} {g : Nat} (hg : 0 < g)
    (hdvd : ∀ c ∈ cs, g ∣ c.natAbs) :
    zPolyContent (cs.map fun c => c.ediv (g : Int)) * g = zPolyContent cs := by
  have hmap : (cs.map fun c => c.ediv (g : Int)).map (· * (g : Int)) = cs := by
    apply List.ext_getElem (by rw [List.length_map, List.length_map])
    intro i hi1 hi2
    simp only [List.getElem_map]
    exact int_ediv_exact_nat hg (hdvd _ (List.getElem_mem hi2))
  rw [← zPolyContent_map_mul_nat, hmap]

/-- Exact canonicalisation reduction: dividing `(cs, den)` (`0 < den`, normal nonzero `cs`)
by `g = gcd(content(cs), den)` yields a canonical representation with identical rational poly. -/
theorem fmpq_poly_canonicalise_div {cs : FmpzPoly} {den : Nat}
    (hd : 0 < den) (hn : zPolyIsNormal cs) (hne : cs ≠ []) :
    let g := Nat.gcd (zPolyContent cs) den
    let cs' := cs.map fun c => c.ediv (g : Int)
    let den' := den / g
    0 < g ∧ 0 < den' ∧ zPolyIsNormal cs' ∧ cs' ≠ [] ∧
    Nat.gcd (zPolyContent cs') den' = 1 ∧
    qPolyOfZPoly cs' den' = qPolyOfZPoly cs den := by
  intro g cs' den'
  have hgPos : 0 < g := Nat.pos_of_ne_zero fun h0 =>
    Nat.ne_of_gt hd (Nat.gcd_eq_zero_iff.mp h0).2
  have hgDvdDen : g ∣ den := Nat.gcd_dvd_right _ _
  have hgDvdCont : g ∣ zPolyContent cs := Nat.gcd_dvd_left _ _
  have hgDvdMem : ∀ c ∈ cs, g ∣ c.natAbs := fun c hc =>
    Nat.dvd_trans hgDvdCont (zPolyContent_dvd_mem hc)
  have hden'Pos : 0 < den' := Nat.div_pos (Nat.le_of_dvd hd hgDvdDen) hgPos
  have hden'Mul : den' * g = den := Nat.div_mul_cancel hgDvdDen
  have hcs'Ne : cs' ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
  have hcs'Norm : zPolyIsNormal cs' := by
    apply zPolyIsNormal_of_last_ne_zero
    right
    have hlast := zPolyIsNormal_last_ne_zero hn hne
    have hidx : cs.length - 1 < cs.length := list_last_idx hne
    have hmem : cs[cs.length - 1]'hidx ∈ cs := List.getElem_mem hidx
    have hget : cs'.getD (cs'.length - 1) 0 = (cs[cs.length - 1]'hidx).ediv (g : Int) := by
      have hidx' : cs'.length - 1 < cs'.length := by rw [List.length_map]; exact hidx
      rw [list_getD_lt hidx']
      simp only [cs', List.length_map, List.getElem_map]
    rw [hget]
    intro h0
    have hm := int_ediv_exact_nat hgPos (hgDvdMem _ hmem)
    rw [h0, Int.zero_mul] at hm
    rw [list_getD_lt hidx] at hlast
    exact hlast hm.symm
  have hgcd1 : Nat.gcd (zPolyContent cs') den' = 1 := by
    have hmul : Nat.gcd (zPolyContent cs') den' * g = 1 * g := by
      rw [← Nat.gcd_mul_right (zPolyContent cs') g den',
        zPolyContent_div_exact hgPos hgDvdMem, hden'Mul, Nat.one_mul]
    exact Nat.eq_of_mul_eq_mul_right hgPos hmul
  have hpoly : qPolyOfZPoly cs' den' = qPolyOfZPoly cs den := by
    apply qPoly_eq_of_normal_getD (qPolyOfZPoly_isNormal _ _) (qPolyOfZPoly_isNormal _ _)
    intro i
    rw [qPolyOfZPoly_getD, qPolyOfZPoly_getD]
    apply (rat_div_eq_iff_int_mul hden'Pos hd).mpr
    by_cases hi : i < cs.length
    · have hi' : i < cs'.length := by rw [List.length_map]; exact hi
      have hget' : cs'.getD i 0 = (cs[i]'hi).ediv (g : Int) := by
        rw [list_getD_lt hi']; simp only [cs', List.getElem_map]
      rw [hget', list_getD_lt hi]
      have hmulC := int_ediv_exact_nat hgPos (hgDvdMem _ (List.getElem_mem hi))
      have hdenI : (den : Int) = (den' : Int) * (g : Int) := by
        rw [← Int.natCast_mul, hden'Mul]
      rw [hdenI, ← Int.mul_assoc, Int.mul_right_comm, hmulC]
    · rw [list_getD_eq_zero_of_le (by rw [List.length_map]; exact Nat.le_of_not_lt hi),
        list_getD_eq_zero_of_le (Nat.le_of_not_lt hi), Int.zero_mul, Int.zero_mul]
  exact ⟨hgPos, hden'Pos, hcs'Norm, hcs'Ne, hgcd1, hpoly⟩

theorem fmpq_poly_neg_raw (cs : FmpzPoly) (den : Int) :
    qPolyNormalise ((cs.map (- ·)).map fun c : Int => (c : Rat) / (den : Rat)) =
      qPolyNeg (qPolyNormalise (cs.map fun c : Int => (c : Rat) / (den : Rat))) := by
  apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_neg _)
  intro i
  unfold qPolyNeg
  rw [qPolyNormalise_getD, qPolyNormalise_getD, qPolyDivMap_getD,
    list_map_getD (- ·) 0 0 Int.neg_zero cs i,
    list_map_getD (- ·) 0 0 Rat.neg_zero _ i,
    qPolyNormalise_getD, qPolyDivMap_getD, Rat.intCast_neg, r_neg_div]

theorem fmpq_poly_neg_canon {cs : FmpzPoly} {den : Nat}
    (_hd : 0 < den) (hn : zPolyIsNormal cs) (hz : cs = [] → den = 1)
    (hg : cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) :
    let cs' := cs.map (- ·)
    zPolyIsNormal cs' ∧ (cs' = [] → den = 1) ∧
    (cs' ≠ [] → Nat.gcd (zPolyContent cs') den = 1) ∧
    qPolyOfZPoly cs' den = qPolyNeg (qPolyOfZPoly cs den) := by
  intro cs'
  have hcont : zPolyContent cs' = zPolyContent cs := by
    unfold zPolyContent cs'
    suffices ∀ acc (l : FmpzPoly),
        (l.map (- ·)).foldl (fun g c => Nat.gcd g c.natAbs) acc =
          l.foldl (fun g c => Nat.gcd g c.natAbs) acc from this 0 cs
    intro acc l; induction l generalizing acc with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, List.foldl_cons, Int.natAbs_neg]
      exact ih _
  have hnorm : zPolyIsNormal cs' := by
    apply zPolyIsNormal_of_last_ne_zero
    by_cases hne : cs' = []
    · exact Or.inl hne
    · right
      have hcsNe : cs ≠ [] := fun h => hne (List.map_eq_nil_iff.mpr h)
      have hlast := zPolyIsNormal_last_ne_zero hn hcsNe
      have hidx : cs.length - 1 < cs.length := list_last_idx hcsNe
      have hidx' : cs'.length - 1 < cs'.length := by rw [List.length_map]; exact hidx
      rw [list_getD_lt hidx']
      simp only [cs', List.length_map, List.getElem_map]
      rw [list_getD_lt hidx] at hlast
      exact fun h => hlast (Int.neg_eq_zero.mp h)
  refine ⟨hnorm, fun h => hz (List.map_eq_nil_iff.mp h),
    fun h => by rw [hcont]; exact hg fun hc => h (List.map_eq_nil_iff.mpr hc), ?_⟩
  exact fmpq_poly_neg_raw cs (den : Int)

theorem fmpq_poly_neg_both_raw (cs : FmpzPoly) (den : Int) :
    qPolyNormalise ((cs.map (- ·)).map fun c : Int => (c : Rat) / ((-den : Int) : Rat)) =
      qPolyNormalise (cs.map fun c : Int => (c : Rat) / (den : Rat)) := by
  apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_normalise _)
  intro i
  rw [qPolyNormalise_getD, qPolyNormalise_getD, qPolyDivMap_getD, qPolyDivMap_getD,
    list_map_getD (- ·) 0 0 Int.neg_zero cs i, Rat.intCast_neg, Rat.intCast_neg, r_neg_div_neg]

theorem fmpq_poly_make_monic_raw {cs : FmpzPoly} {den : Nat}
    (hd : 0 < den) (hn : zPolyIsNormal cs) (hne : cs ≠ []) :
    let lc := cs.getD (cs.length - 1) 0
    lc ≠ 0 ∧
    qPolyNormalise (cs.map fun c : Int => (c : Rat) / (lc : Rat)) =
      qPolyMakeMonic (qPolyOfZPoly cs den) := by
  intro lc
  have hlc : lc ≠ 0 := zPolyIsNormal_last_ne_zero hn hne
  refine ⟨hlc, ?_⟩
  let P := qPolyOfZPoly cs den
  have hPnorm : qPolyIsNormal P := qPolyOfZPoly_isNormal cs den
  have hPne : P ≠ [] := fun h => hne ((qPolyOfZPoly_eq_nil_iff hn hd).mp h)
  have hPlead : qPolyLead P = (lc : Rat) / ((den : Nat) : Rat) := by
    rw [qPolyLead_eq_getD hPnorm hPne, qPolyOfZPoly_length hn hd, qPolyOfZPoly_getD]
  rw [qPolyMakeMonic_eq_scale hPnorm hPne, hPlead]
  apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_scale _ _)
  intro i
  rw [qPolyNormalise_getD, qPolyDivMap_getD, qPolyScale_getD, qPolyOfZPoly_getD]
  exact r_div_eq_inv_div_mul (rat_natCast_ne_zero (Nat.ne_of_gt hd))

theorem fmpq_poly_scale_frac_raw {cs : FmpzPoly} {den : Nat} {zn zd : Int}
    (hd : 0 < den) (hzd : zd ≠ 0) :
    ((den : Int) * zd ≠ 0) ∧
    qPolyNormalise ((cs.map (· * zn)).map fun c : Int =>
      (c : Rat) / (((den : Int) * zd : Int) : Rat)) =
      qPolyScale ((zn : Rat) / (zd : Rat)) (qPolyOfZPoly cs den) := by
  refine ⟨Int.mul_ne_zero (int_natCast_ne_zero hd) hzd, ?_⟩
  apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_scale _ _)
  intro i
  rw [qPolyNormalise_getD, qPolyDivMap_getD, qPolyScale_getD, qPolyOfZPoly_getD,
    list_map_getD (· * zn) 0 0 (Int.zero_mul zn) cs i,
    Rat.intCast_mul, Rat.intCast_mul, rat_intCast_natCast, r_mul_div_mul, Rat.mul_comm]

/-! ## 4. Cleared-Denominator `add`, `sub`, & `mul` Identities -/

theorem fmpq_poly_add_raw {csA csB : FmpzPoly} {da db : Nat} {csR : FmpzPoly}
    (hda : 0 < da) (hdb : 0 < db)
    (hlen : csR.length = max csA.length csB.length)
    (hget : ∀ i, i < csR.length →
      csR.getD i 0 =
        csA.getD i 0 * ((db / Nat.gcd da db : Nat) : Int) +
        csB.getD i 0 * ((da / Nat.gcd da db : Nat) : Int)) :
    let g := Nat.gcd da db
    let newDen := (da / g) * db
    0 < newDen ∧
    qPolyNormalise (csR.map fun c : Int => (c : Rat) / ((newDen : Nat) : Rat)) =
      qPolyAdd (qPolyOfZPoly csA da) (qPolyOfZPoly csB db) := by
  intro g newDen
  have hgPos : 0 < g :=
    Nat.pos_of_ne_zero fun h => Nat.ne_of_gt hda (Nat.gcd_eq_zero_iff.mp h).1
  have hda' : 0 < da / g := Nat.div_pos (Nat.le_of_dvd hda (Nat.gcd_dvd_left _ _)) hgPos
  have hdb' : 0 < db / g := Nat.div_pos (Nat.le_of_dvd hdb (Nat.gcd_dvd_right _ _)) hgPos
  have hnewPos : 0 < newDen := Nat.mul_pos hda' hdb
  have hdenA : newDen = da * (db / g) := by
    have h1 : (da / g) * g = da := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have h2 : (db / g) * g = db := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have h3 : newDen = (da / g) * ((db / g) * g) := congrArg (da / g * ·) h2.symm
    rw [h3, ← Nat.mul_assoc, Nat.mul_right_comm, h1]
  have hdenB : newDen = db * (da / g) := Nat.mul_comm _ _
  refine ⟨hnewPos, ?_⟩
  apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_add _ _)
  intro i
  rw [qPolyNormalise_getD, qPolyAdd_getD, qPolyOfZPoly_getD, qPolyOfZPoly_getD,
    list_map_getD (fun c : Int => (c : Rat) / ((newDen : Nat) : Rat)) 0 0 (r_zero_div _) csR i]
  by_cases hi : i < csR.length
  · rw [hget i hi]
    have hda'R : ((da / g : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.ne_of_gt hda')
    have hdb'R : ((db / g : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.ne_of_gt hdb')
    have hnewA : ((newDen : Nat) : Rat) = ((da : Nat) : Rat) * ((db / g : Nat) : Rat) := by
      rw [hdenA, Rat.natCast_mul]
    have hnewB : ((newDen : Nat) : Rat) = ((db : Nat) : Rat) * ((da / g : Nat) : Rat) := by
      rw [hdenB, Rat.natCast_mul]
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul,
      rat_intCast_natCast, rat_intCast_natCast]
    exact r_add_frac hda'R hdb'R hnewA hnewB
  · rw [list_getD_eq_zero_of_le (Nat.le_of_not_lt hi),
      list_getD_eq_zero_of_le (Nat.le_trans (Nat.le_max_left _ _) (hlen ▸ Nat.le_of_not_lt hi)),
      list_getD_eq_zero_of_le (Nat.le_trans (Nat.le_max_right _ _) (hlen ▸ Nat.le_of_not_lt hi))]
    change (0 : Rat) / ((newDen : Nat) : Rat) =
      (0 : Rat) / ((da : Nat) : Rat) + (0 : Rat) / ((db : Nat) : Rat)
    rw [r_zero_div, r_zero_div, r_zero_div, Rat.add_zero]

theorem fmpq_poly_sub_raw {csA csB : FmpzPoly} {da db : Nat} {csR : FmpzPoly}
    (hda : 0 < da) (hdb : 0 < db)
    (hlen : csR.length = max csA.length csB.length)
    (hget : ∀ i, i < csR.length →
      csR.getD i 0 =
        csA.getD i 0 * ((db / Nat.gcd da db : Nat) : Int) -
        csB.getD i 0 * ((da / Nat.gcd da db : Nat) : Int)) :
    let g := Nat.gcd da db
    let newDen := (da / g) * db
    0 < newDen ∧
    qPolyNormalise (csR.map fun c : Int => (c : Rat) / ((newDen : Nat) : Rat)) =
      qPolySub (qPolyOfZPoly csA da) (qPolyOfZPoly csB db) := by
  intro g newDen
  have hneg : qPolyOfZPoly (csB.map (- ·)) db = qPolyNeg (qPolyOfZPoly csB db) :=
    fmpq_poly_neg_raw csB (db : Int)
  have hadd := fmpq_poly_add_raw (csA := csA) (csB := csB.map (- ·)) (csR := csR)
    hda hdb (by rw [List.length_map]; exact hlen) (fun i hi => by
      rw [hget i hi, list_map_getD (- ·) 0 0 Int.neg_zero csB i, Int.neg_mul, Int.sub_eq_add_neg])
  refine ⟨hadd.1, ?_⟩
  rw [hadd.2, hneg]; rfl

theorem evalQPolyComplex_divMap (cs : FmpzPoly) (den : Int) (z : CComplex) :
    evalQPolyComplex (qPolyNormalise (cs.map fun c : Int => (c : Rat) / (den : Rat))) z =
      CComplex.ofRat ((1 : Rat) / (den : Rat)) * evalZPolyComplex cs z := by
  have hsc : qPolyNormalise (cs.map fun c : Int => (c : Rat) / (den : Rat)) =
      qPolyScale ((1 : Rat) / (den : Rat)) (zPolyToQ cs) := by
    apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_scale _ _)
    intro i
    rw [qPolyNormalise_getD, qPolyDivMap_getD, qPolyScale_getD,
      zPolyToQ, list_map_getD (fun c : Int => (c : Rat)) 0 0 rfl cs i,
      Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
  rw [hsc, evQ_scale, evalZPolyComplex_eq_evalQPolyComplex]

theorem evalQPolyComplex_ofZPoly (cs : FmpzPoly) (den : Nat) (z : CComplex) :
    evalQPolyComplex (qPolyOfZPoly cs den) z =
      CComplex.ofRat ((1 : Rat) / ((den : Int) : Rat)) * evalZPolyComplex cs z :=
  evalQPolyComplex_divMap cs (den : Int) z

theorem fmpq_poly_mul_raw {csA csB : FmpzPoly} {da db : Nat} {csR : FmpzPoly}
    (hda : 0 < da) (hdb : 0 < db) (_hA : csA ≠ []) (_hB : csB ≠ [])
    (hlen : csR.length = csA.length + csB.length - 1)
    (hget : ∀ k, k < csR.length →
      csR.getD k 0 = intSum (fun i => csA.getD i 0 * csB.getD (k - i) 0) (k + 1)) :
    0 < da * db ∧
    qPolyNormalise (csR.map fun c : Int => (c : Rat) / (((da * db : Nat) : Int) : Rat)) =
      qPolyMul (qPolyOfZPoly csA da) (qPolyOfZPoly csB db) := by
  refine ⟨Nat.mul_pos hda hdb, ?_⟩
  have hmulZ : zPolyNormalise csR = zPolyMul csA csB := by
    apply zPoly_eq_of_normal_getD (zPolyIsNormal_normalise _) (zPolyIsNormal_mul _ _)
    intro k
    rw [zPolyNormalise_getD, zPolyMul_getD]
    by_cases hk : k < csR.length
    · rw [hget k hk]
    · rw [list_getD_eq_zero_of_le (Nat.le_of_not_lt hk)]
      symm
      rw [intSum_congr (g := fun _ => 0) (fun i _ => by
        by_cases hia : i < csA.length
        · rw [list_getD_eq_zero_of_le
            (nat_le_sub_of_add_sub_one_le hia (hlen ▸ Nat.le_of_not_lt hk)), Int.mul_zero]
        · rw [list_getD_eq_zero_of_le (Nat.le_of_not_lt hia), Int.zero_mul]), intSum_zero]
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z
  rw [evalQPolyComplex_divMap]
  have hnormEval : evalZPolyComplex csR z = evalZPolyComplex (zPolyMul csA csB) z := by
    rw [← evalZPolyComplex_normalise csR, hmulZ]
  rw [hnormEval, evalZPolyComplex_mul, evQ_mul,
    evalQPolyComplex_ofZPoly, evalQPolyComplex_ofZPoly]
  have hrat : ((1 : Rat) / (((da * db : Nat) : Int) : Rat)) =
      ((1 : Rat) / ((da : Int) : Rat)) * ((1 : Rat) / ((db : Int) : Rat)) := by
    rw [Int.natCast_mul, Rat.intCast_mul, Rat.div_def, Rat.div_def, Rat.div_def,
      Rat.one_mul, Rat.one_mul, Rat.one_mul, Rat.inv_mul_rev, Rat.mul_comm]
  rw [hrat, ← cComplex_ofRat_mul']
  exact cc_mul_swap2 _ _ _ _

/-! ## 5. Scaled Pseudo-Division to Exact `qPolyDivremSpec` -/

private theorem cc_divrem_alg (a b c d e : CComplex) :
    a * (b * c + d) = (a * b + e) * c + (a * d - e * c) := by
  rw [cc_mul_add, cc_add_mul, cc_sub_eq, cc_mul_assoc, cc_add_swap2, cc_add_neg, cc_add_zero]

/-- One step of the scaled pseudo-division loop in `fmpq_poly_divrem`:
updates `(qbuf, w, steps)` while preserving `lb^steps * A_z = qbuf * B_z + w` in `Z[x]`. -/
theorem qPolyDivrem_step {csA csB qOld qNew wOld wNew : FmpzPoly} {k steps : Nat} {c : Int}
    (_hB : csB ≠ [])
    (hc : c = wOld.getD (k + csB.length - 1) 0)
    (hInv : zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) steps) csA =
      zPolyAdd (zPolyMul qOld csB) wOld)
    (hHiOld : ∀ i, k + csB.length ≤ i → wOld.getD i 0 = 0)
    (hLoQOld : ∀ i, i ≤ k → qOld.getD i 0 = 0)
    (hqNew : ∀ i, qNew.getD i 0 =
      if i = k then c
      else if k < i then qOld.getD i 0 * csB.getD (csB.length - 1) 0
      else 0)
    (hwNew : ∀ i, wNew.getD i 0 =
      if i < k then wOld.getD i 0 * csB.getD (csB.length - 1) 0
      else if i < k + csB.length - 1 then
        wOld.getD i 0 * csB.getD (csB.length - 1) 0 - c * csB.getD (i - k) 0
      else 0) :
    zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) (steps + 1)) csA =
      zPolyAdd (zPolyMul qNew csB) wNew := by
  let lb := csB.getD (csB.length - 1) 0
  have hBPos : 1 ≤ csB.length := list_len_pos _hB
  have hqRel : zPolyNormalise qNew = zPolyAdd (zPolyScale lb qOld) (zPolyShift k [c]) := by
    apply zPoly_eq_of_normal_getD (zPolyIsNormal_normalise _) (zPolyIsNormal_add _ _)
    intro i
    rw [zPolyNormalise_getD, hqNew i, zPolyAdd_getD, zPolyScale_getD]
    have hsh : (zPolyShift k [c]).getD i 0 = if i = k then c else 0 := by
      rw [zPolyShift_getD]
      by_cases hik : i < k
      · simp only [hik, Nat.ne_of_lt hik, ↓reduceIte]
      · by_cases heq : i = k
        · subst heq; simp only [hik, Nat.sub_self, List.getD_cons_zero, ↓reduceIte]
        · have hgt : 1 ≤ i - k :=
            Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hik) (Ne.symm heq))
          simp only [hik, heq, ↓reduceIte]
          exact list_getD_eq_zero_of_le hgt
    rw [hsh]
    by_cases heq : i = k
    · subst heq
      rw [hLoQOld i (Nat.le_refl i)]
      simp only [↓reduceIte, Int.mul_zero, Int.zero_add]
    · by_cases hgt : k < i
      · simp only [heq, hgt, ↓reduceIte, lb, Int.mul_comm, Int.add_zero]
      · rw [hLoQOld i (Nat.le_of_not_lt hgt)]
        simp only [heq, hgt, ↓reduceIte, Int.mul_zero, Int.add_zero]
  have hwRel : zPolyNormalise wNew =
      zPolySub (zPolyScale lb wOld) (zPolyMul (zPolyShift k [c]) csB) := by
    apply zPoly_eq_of_normal_getD (zPolyIsNormal_normalise _) (zPolyIsNormal_sub _ _)
    intro i
    rw [zPolyNormalise_getD, hwNew i, zPolySub_getD, zPolyScale_getD]
    have hmul : (zPolyMul (zPolyShift k [c]) csB).getD i 0 =
        if k ≤ i then c * csB.getD (i - k) 0 else 0 := by
      have h1 : zPolyMul (zPolyShift k [c]) csB =
          zPolyNormalise (zPolyShift k (zPolyScale c csB)) := by
        apply zPoly_eq_of_normal_evalC (zPolyIsNormal_mul _ _) (zPolyIsNormal_normalise _)
        intro w
        rw [evalZPolyComplex_normalise, evalZPolyComplex_mul, evalZPolyComplex_shift,
          evalZPolyComplex_shift, evalZPolyComplex_scale]
        have hsc1 : evalZPolyComplex [c] w = CComplex.ofRat (c : Rat) := by
          rw [evalZPolyComplex_eq_evalQPolyComplex]
          exact evalQPolyComplex_singleton (c : Rat) w
        rw [hsc1]; exact cc_mul_assoc _ _ _
      rw [h1, zPolyNormalise_getD, zPolyShift_getD]
      by_cases hik : i < k
      · simp only [hik, Nat.not_le.mpr hik, ↓reduceIte]
      · simp only [hik, Nat.le_of_not_lt hik, ↓reduceIte, zPolyScale_getD]
    rw [hmul]
    by_cases hik : i < k
    · simp only [hik, Nat.not_le.mpr hik, ↓reduceIte, lb, Int.sub_zero, Int.mul_comm]
    · by_cases hmid : i < k + csB.length - 1
      · simp only [hik, hmid, Nat.le_of_not_lt hik, ↓reduceIte, lb, Int.mul_comm]
      · by_cases htop : i = k + csB.length - 1
        · subst htop
          have hsub : k + csB.length - 1 - k = csB.length - 1 := by
            rw [Nat.sub_right_comm, Nat.add_sub_cancel_left]
          have hgeK : k ≤ k + csB.length - 1 :=
            Nat.le_sub_of_add_le (Nat.add_le_add_left hBPos k)
          simp only [hik, hmid, hgeK, ↓reduceIte, hsub, lb]
          rw [← hc, Int.mul_comm lb, Int.sub_self]
        · have hge : k + csB.length ≤ i := by
            have hlt : k + csB.length - 1 + 1 ≤ i :=
              Nat.lt_of_le_of_ne (Nat.le_of_not_lt hmid) (Ne.symm htop)
            rwa [Nat.sub_add_cancel (Nat.le_trans hBPos (Nat.le_add_left _ _))] at hlt
          have hbi : csB.getD (i - k) 0 = 0 :=
            list_getD_eq_zero_of_le (Nat.le_sub_of_add_le' hge)
          have hwi : wOld.getD i 0 = 0 := hHiOld i hge
          simp only [hik, hmid, Nat.le_of_not_lt hik, ↓reduceIte]
          rw [hbi, hwi, Int.mul_zero, Int.mul_zero, Int.sub_self]
  apply zPoly_eq_of_normal_evalC (zPolyIsNormal_scale _ _) (zPolyIsNormal_add _ _)
  intro z
  have hInvZ := congrArg (fun p => evalZPolyComplex p z) hInv
  rw [evalZPolyComplex_scale, evalZPolyComplex_add, evalZPolyComplex_mul] at hInvZ
  have hqZ : evalZPolyComplex qNew z =
      CComplex.ofRat (lb : Rat) * evalZPolyComplex qOld z +
        evalZPolyComplex (zPolyShift k [c]) z := by
    rw [← evalZPolyComplex_normalise qNew, hqRel, evalZPolyComplex_add, evalZPolyComplex_scale]
  have hwZ : evalZPolyComplex wNew z =
      CComplex.ofRat (lb : Rat) * evalZPolyComplex wOld z -
        evalZPolyComplex (zPolyShift k [c]) z * evalZPolyComplex csB z := by
    rw [← evalZPolyComplex_normalise wNew, hwRel, evalZPolyComplex_sub,
      evalZPolyComplex_scale, evalZPolyComplex_mul]
  rw [evalZPolyComplex_scale, evalZPolyComplex_add, evalZPolyComplex_mul, hqZ, hwZ]
  have hpow : (polyIntPow lb (steps + 1) : Rat) = (lb : Rat) * (polyIntPow lb steps : Rat) :=
    Rat.intCast_mul lb (polyIntPow lb steps)
  rw [hpow, ← cComplex_ofRat_mul', cc_mul_assoc, hInvZ]
  exact cc_divrem_alg _ _ _ _ _

private theorem cc_divrem_scaled_alg {sd da db idb p a q b w : CComplex}
    (hinv : p * a = q * b + w) (h1 : db * idb = 1) (h2 : sd * p = da) :
    da * a = sd * db * q * (idb * b) + sd * w := by
  rw [← h2, cc_mul_assoc, hinv, cc_mul_add]
  congr 1
  rw [cc_mul_swap2 (sd * db) q idb b, cc_mul_assoc sd db idb, h1, cc_mul_one]

/-- Turn the final scaled integer pseudo-division identity into exact `qPolyDivremSpec`. -/
theorem qPolyDivrem_of_scaled {csA csB qbuf w : FmpzPoly} {da db steps : Nat}
    (hda : 0 < da) (hdb : 0 < db)
    (_hnA : zPolyIsNormal csA) (hnB : zPolyIsNormal csB) (hBne : csB ≠ [])
    (hInv : zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) steps) csA =
      zPolyAdd (zPolyMul qbuf csB) w)
    (hwDeg : ∀ i, csB.length - 1 ≤ i → w.getD i 0 = 0) :
    let lb := csB.getD (csB.length - 1) 0
    let scaleDen : Int := polyIntPow lb steps * (da : Int)
    let Qp := qPolyNormalise ((qbuf.map (· * (db : Int))).map fun c : Int =>
      (c : Rat) / (scaleDen : Rat))
    let Rp := qPolyNormalise (w.map fun c : Int => (c : Rat) / (scaleDen : Rat))
    scaleDen ≠ 0 ∧
    qPolyDivremSpec Qp Rp (qPolyOfZPoly csA da) (qPolyOfZPoly csB db) := by
  intro lb scaleDen Qp Rp
  have hlb : lb ≠ 0 := zPolyIsNormal_last_ne_zero hnB hBne
  have hpowNz : polyIntPow lb steps ≠ 0 := by
    rw [polyIntPow_eq_pow]; exact Int.pow_ne_zero hlb
  have hsd : scaleDen ≠ 0 := Int.mul_ne_zero hpowNz (int_natCast_ne_zero hda)
  refine ⟨hsd, ?_⟩
  let A := qPolyOfZPoly csA da
  let B := qPolyOfZPoly csB db
  have hBnorm : qPolyIsNormal B := qPolyOfZPoly_isNormal csB db
  have hBneQ : B ≠ [] := fun h => hBne ((qPolyOfZPoly_eq_nil_iff hnB hdb).mp h)
  have hRpLen : Rp = [] ∨ Rp.length < B.length := by
    by_cases h0 : Rp = []
    · exact Or.inl h0
    · right
      have hlast : Rp.getD (Rp.length - 1) 0 ≠ 0 :=
        qPolyIsNormal_last_ne_zero (qPolyIsNormal_normalise _) h0
      have hget : Rp.getD (Rp.length - 1) 0 =
          (w.getD (Rp.length - 1) 0 : Rat) / (scaleDen : Rat) := by
        simp only [Rp, qPolyNormalise_getD, qPolyDivMap_getD]
      rw [hget] at hlast
      have hlt : Rp.length - 1 < csB.length - 1 := by
        apply Nat.lt_of_not_ge
        intro hge
        have hw0 : w.getD (Rp.length - 1) 0 = 0 := hwDeg _ hge
        rw [hw0] at hlast
        exact hlast (r_zero_div _)
      rw [qPolyOfZPoly_length hnB hdb]
      have h1 := Nat.add_lt_add_right hlt 1
      rwa [Nat.sub_add_cancel (list_len_pos h0), Nat.sub_add_cancel (list_len_pos hBne)] at h1
  refine ⟨by rwa [← hBnorm], qPolyIsNormal_normalise _, qPolyIsNormal_normalise _,
    by rwa [← hBnorm], ?_⟩
  rw [← hBnorm]
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_add _ _)
  intro z
  rw [evQ_add, evQ_mul, evalQPolyComplex_normalise,
    evalQPolyComplex_ofZPoly, evalQPolyComplex_ofZPoly]
  have hQev : evalQPolyComplex Qp z =
      CComplex.ofRat ((1 : Rat) / (scaleDen : Rat)) * CComplex.ofRat ((db : Int) : Rat) *
        evalZPolyComplex qbuf z := by
    rw [evalQPolyComplex_divMap]
    have hmap : evalZPolyComplex (qbuf.map (· * (db : Int))) z =
        CComplex.ofRat ((db : Int) : Rat) * evalZPolyComplex qbuf z := by
      have heq : qbuf.map (· * (db : Int)) = qbuf.map ((db : Int) * ·) := by
        congr 1; funext x; exact Int.mul_comm x _
      rw [heq, evalZPolyComplex_map_scale]
    rw [hmap]; exact (cc_mul_assoc _ _ _).symm
  have hRev : evalQPolyComplex Rp z =
      CComplex.ofRat ((1 : Rat) / (scaleDen : Rat)) * evalZPolyComplex w z :=
    evalQPolyComplex_divMap w scaleDen z
  rw [hQev, hRev]
  have hInvZ := congrArg (fun p => evalZPolyComplex p z) hInv
  rw [evalZPolyComplex_scale, evalZPolyComplex_add, evalZPolyComplex_mul] at hInvZ
  have hdbR : ((db : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (int_natCast_ne_zero hdb)
  have hpowR : (polyIntPow lb steps : Rat) ≠ 0 := rat_intCast_ne_zero hpowNz
  have hsdR : (scaleDen : Rat) = (polyIntPow lb steps : Rat) * ((da : Int) : Rat) :=
    Rat.intCast_mul _ _
  have hc1 : CComplex.ofRat ((db : Int) : Rat) *
      CComplex.ofRat ((1 : Rat) / ((db : Int) : Rat)) = 1 := by
    rw [cComplex_ofRat_mul', Rat.mul_comm, Rat.div_mul_cancel hdbR]; rfl
  have hc2 : CComplex.ofRat ((1 : Rat) / (scaleDen : Rat)) *
      CComplex.ofRat (polyIntPow lb steps : Rat) =
      CComplex.ofRat ((1 : Rat) / ((da : Int) : Rat)) := by
    rw [cComplex_ofRat_mul']; congr 1
    rw [hsdR, Rat.div_def, Rat.one_mul, Rat.inv_mul_rev, Rat.mul_assoc,
      Rat.inv_mul_cancel _ hpowR, Rat.mul_one, Rat.div_def, Rat.one_mul]
  exact cc_divrem_scaled_alg hInvZ hc1 hc2

/-! ## 6. Euclidean GCD, Extended Euclidean Bézout + Degree Bounds, & Modular Inverse -/

theorem qPolyMulRaw_getD (p r : FmpqPoly) (k : Nat) :
    (qPolyMulRaw p r).getD k 0 = polyRatSum (fun i => p.getD i 0 * r.getD (k - i) 0) (k + 1) := by
  induction p generalizing k with
  | nil =>
    simp only [qPolyMulRaw, List.getD_nil]; symm
    rw [polyRatSum_congr (g := fun _ => 0) (fun _ _ => Rat.zero_mul _), polyRatSum_zero]
  | cons x xs ih =>
    simp only [qPolyMulRaw]
    have hadd : ∀ u v i, (qPolyAddRaw u v).getD i 0 = u.getD i 0 + v.getD i 0 := by
      intro u v i; rw [← qPolyNormalise_getD]; exact qPolyAdd_getD u v i
    rw [hadd, list_map_getD (x * ·) 0 0 (Rat.mul_zero x) r k]
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, Nat.sub_zero, polyRatSum]
      rw [Rat.add_zero, Rat.zero_add]
    | succ j =>
      simp only [List.getD_cons_succ, ih j]
      have hsh : ∀ (f : Nat → Rat) n,
          f 0 + polyRatSum (fun i => f (i + 1)) n = polyRatSum f (n + 1) := by
        intro f n; induction n with
        | zero => simp only [polyRatSum]; rw [Rat.add_zero, Rat.zero_add]
        | succ t iht =>
          change f 0 + (polyRatSum (fun i => f (i + 1)) t + f (t + 1)) =
            polyRatSum f (t + 1) + f (t + 1)
          rw [← iht, Rat.add_assoc]
      rw [← hsh (fun i => (x :: xs).getD i 0 * r.getD (j + 1 - i) 0) (j + 1)]
      congr 1; apply polyRatSum_congr; intro i _
      simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]

theorem qPolyMul_getD (p r : FmpqPoly) (k : Nat) :
    (qPolyMul p r).getD k 0 = polyRatSum (fun i => p.getD i 0 * r.getD (k - i) 0) (k + 1) := by
  unfold qPolyMul; rw [qPolyNormalise_getD, qPolyMulRaw_getD]

theorem qPolyMul_length_eq {a b : FmpqPoly} (ha : qPolyIsNormal a) (hb : qPolyIsNormal b)
    (hane : a ≠ []) (hbne : b ≠ []) :
    (qPolyMul a b).length = a.length + b.length - 1 := by
  let da := a.length - 1
  let db := b.length - 1
  have haL : a.length = da + 1 := (Nat.sub_add_cancel (list_len_pos hane)).symm
  have hbL : b.length = db + 1 := (Nat.sub_add_cancel (list_len_pos hbne)).symm
  have hsum : a.length + b.length - 1 = da + db + 1 := by
    rw [haL, hbL, ← Nat.add_assoc, Nat.add_right_comm da 1 db, Nat.add_sub_cancel]
  rw [hsum]
  have htop : (qPolyMul a b).getD (da + db) 0 ≠ 0 := by
    rw [qPolyMul_getD]
    rw [polyRatSum_single _ (Nat.lt_succ_of_le (Nat.le_add_right da db))]
    · rw [Nat.add_sub_cancel_left]
      intro h0
      exact (Rat.mul_eq_zero.mp h0).elim
        (qPolyIsNormal_last_ne_zero ha hane) (qPolyIsNormal_last_ne_zero hb hbne)
    · intro i _ hneI
      by_cases hlt : i < da
      · have hbi : b.length ≤ da + db - i := by
          rw [hbL]
          apply Nat.le_sub_of_add_le
          rw [Nat.add_assoc, Nat.add_comm 1 i, Nat.add_comm db]
          exact Nat.add_le_add_right hlt db
        rw [list_getD_eq_zero_of_le hbi, Rat.mul_zero]
      · have hai : a.length ≤ i := by
          rw [haL]; exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hneI)
        rw [list_getD_eq_zero_of_le hai, Rat.zero_mul]
  have hge : da + db + 1 ≤ (qPolyMul a b).length := by
    apply Nat.le_of_not_gt
    intro hlt
    exact htop (list_getD_eq_zero_of_le (Nat.le_of_lt_succ hlt))
  have hle : (qPolyMul a b).length ≤ da + db + 1 := by
    apply Nat.le_of_not_gt
    intro hgt
    have hne : qPolyMul a b ≠ [] := fun h => by
      rw [h] at hgt; exact Nat.not_lt_zero _ hgt
    have hlast := qPolyIsNormal_last_ne_zero (qPolyIsNormal_mul a b) hne
    rw [qPolyMul_getD] at hlast
    have hm : da + db + 1 ≤ (qPolyMul a b).length - 1 := by
      have h1 : da + db + 1 + 1 ≤ (qPolyMul a b).length := hgt
      have h2 := Nat.sub_le_sub_right h1 1
      rwa [Nat.add_sub_cancel] at h2
    have h0 : polyRatSum (fun i => a.getD i 0 * b.getD ((qPolyMul a b).length - 1 - i) 0)
        ((qPolyMul a b).length - 1 + 1) = 0 := by
      rw [polyRatSum_congr (g := fun _ => 0) (fun i _ => by
        by_cases hia : i < a.length
        · rw [list_getD_eq_zero_of_le (nat_le_sub_of_add_sub_one_le hia (hsum.symm ▸ hm)),
            Rat.mul_zero]
        · rw [list_getD_eq_zero_of_le (Nat.le_of_not_lt hia), Rat.zero_mul]), polyRatSum_zero]
    exact hlast h0
  exact Nat.le_antisymm hle hge

theorem qPolyMul_length_le (a b : FmpqPoly) (ha : qPolyIsNormal a) (hb : qPolyIsNormal b) :
    (qPolyMul a b).length ≤ if a = [] ∨ b = [] then 0 else a.length + b.length - 1 := by
  by_cases ha0 : a = []
  · subst ha0; exact Nat.zero_le _
  by_cases hb0 : b = []
  · subst hb0; rw [qPolyMul_nil_right]; exact Nat.zero_le _
  simp only [ha0, hb0, or_self, ↓reduceIte]
  rw [qPolyMul_length_eq ha hb ha0 hb0]
  exact Nat.le_refl _

theorem qPolyAdd_length_le (a b : FmpqPoly) : (qPolyAdd a b).length ≤ max a.length b.length := by
  have hraw : ∀ u v : FmpqPoly, (qPolyAddRaw u v).length = max u.length v.length := by
    intro u; induction u with
    | nil => intro v; rw [qPolyAddRaw, List.length_nil, Nat.zero_max]
    | cons x xs ih =>
      intro v; cases v with
      | nil => dsimp only [qPolyAddRaw]; rw [List.length_nil, Nat.max_zero]
      | cons y ys =>
        simp only [qPolyAddRaw, List.length_cons, ih ys]
        exact (Nat.succ_max_succ _ _).symm
  unfold qPolyAdd
  exact Nat.le_trans (qPolyNormalise_length_le _) (by rw [hraw]; exact Nat.le_refl _)

theorem qPolySub_length_le (a b : FmpqPoly) : (qPolySub a b).length ≤ max a.length b.length := by
  unfold qPolySub qPolyNeg
  have h := qPolyAdd_length_le a (qPolyNormalise (b.map (- ·)))
  have h2 := qPolyNormalise_length_le (b.map (- ·))
  rw [List.length_map] at h2
  exact Nat.le_trans h
    (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans h2 (Nat.le_max_right _ _)⟩)

theorem qPolyDivides_length_le {d a : FmpqPoly} (hd : qPolyIsNormal d) (ha : qPolyIsNormal a)
    (hane : a ≠ []) (hdvd : qPolyDivides d a) : d.length ≤ a.length := by
  rcases hdvd with ⟨q, hq⟩
  rw [← ha] at hq
  have hdne : d ≠ [] := by
    intro h; subst h; rw [qPolyMul_nil_right] at hq; exact hane hq
  have hqne : qPolyNormalise q ≠ [] := by
    intro h
    have hm : qPolyMul q d = [] := by
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
      intro z; rw [evQ_mul, ← evalQPolyComplex_normalise q, h, evalQPolyComplex_nil]
      exact cc_zero_mul _
    rw [hm] at hq; exact hane hq
  have hmul : a = qPolyMul (qPolyNormalise q) d := by
    rw [hq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
    intro z; rw [evQ_mul, evQ_mul, evalQPolyComplex_normalise]
  have hlen := qPolyMul_length_eq (qPolyIsNormal_normalise q) hd hqne hdne
  rw [← hmul] at hlen
  have hqL : (qPolyNormalise q).length = ((qPolyNormalise q).length - 1) + 1 :=
    (Nat.sub_add_cancel (list_len_pos hqne)).symm
  rw [hlen, hqL, Nat.add_right_comm _ 1 d.length, Nat.add_sub_cancel]
  exact Nat.le_add_left _ _

theorem qPolyMakeMonic_isMonic {a : FmpqPoly} (hn : qPolyIsNormal a) (hne : a ≠ []) :
    qPolyIsMonic (qPolyMakeMonic a) := by
  have hlc : qPolyLead a ≠ 0 := qPolyLead_ne_zero hn hne
  have hm := qPolyMakeMonic_eq_scale hn hne
  have hlen : (qPolyMakeMonic a).length = a.length := by
    rw [hm]; unfold qPolyScale
    have hnorm : qPolyIsNormal (a.map fun x => ((1 : Rat) / qPolyLead a) * x) := by
      apply qPolyIsNormal_of_last_ne_zero; intro _
      have hidx : a.length - 1 < a.length := list_last_idx hne
      have hidx' : (a.map fun x => ((1 : Rat) / qPolyLead a) * x).length - 1 <
          (a.map fun x => ((1 : Rat) / qPolyLead a) * x).length := by
        rw [List.length_map]; exact hidx
      rw [list_getD_lt hidx']
      simp only [List.length_map, List.getElem_map]
      have haL : a[a.length - 1]'hidx = qPolyLead a := by
        rw [qPolyLead_eq_getD hn hne, list_getD_lt hidx]
      rw [haL, Rat.div_mul_cancel hlc]; exact r_one_ne_zero
    rw [← hnorm, List.length_map]
  have hne' : qPolyMakeMonic a ≠ [] := fun h => by
    rw [h] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
  refine ⟨by rw [hm]; exact qPolyIsNormal_scale _ _, hne', ?_⟩
  rw [qPolyLead_eq_getD (by rw [hm]; exact qPolyIsNormal_scale _ _) hne', hlen, hm,
    qPolyScale_getD, ← qPolyLead_eq_getD hn hne]
  exact Rat.div_mul_cancel hlc

theorem qPolyDivides_scale_left {c : Rat} (hc : c ≠ 0) {d a : FmpqPoly} :
    qPolyDivides (qPolyScale c d) a ↔ qPolyDivides d a := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨qPolyScale c q, ?_⟩
    rw [hq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
    intro z; rw [evQ_mul, evQ_mul, evQ_scale, evQ_scale, ← cc_mul_assoc,
      cc_mul_comm (evalQPolyComplex q z)]
  · rintro ⟨q, hq⟩
    refine ⟨qPolyScale ((1 : Rat) / c) q, ?_⟩
    rw [hq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
    intro z; rw [evQ_mul, evQ_mul, evQ_scale, evQ_scale, ← cc_mul_swap2,
      cComplex_ofRat_inv_mul hc, cc_one_mul]

theorem qPolyDivides_scale_right {c : Rat} (hc : c ≠ 0) {d a : FmpqPoly} :
    qPolyDivides d (qPolyScale c a) ↔ qPolyDivides d a := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨qPolyScale ((1 : Rat) / c) q, ?_⟩
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
    intro z
    have hqz : CComplex.ofRat c * evalQPolyComplex a z =
        evalQPolyComplex q z * evalQPolyComplex d z := by
      have h := congrArg (fun p => evalQPolyComplex p z) hq
      rwa [evalQPolyComplex_normalise, evQ_scale, evQ_mul] at h
    rw [evalQPolyComplex_normalise, evQ_mul, evQ_scale]
    calc evalQPolyComplex a z
        = (CComplex.ofRat ((1 : Rat) / c) * CComplex.ofRat c) * evalQPolyComplex a z := by
          rw [cComplex_ofRat_inv_mul hc, cc_one_mul]
      _ = CComplex.ofRat ((1 : Rat) / c) * (CComplex.ofRat c * evalQPolyComplex a z) :=
          cc_mul_assoc _ _ _
      _ = CComplex.ofRat ((1 : Rat) / c) * (evalQPolyComplex q z * evalQPolyComplex d z) := by
          rw [hqz]
      _ = CComplex.ofRat ((1 : Rat) / c) * evalQPolyComplex q z * evalQPolyComplex d z :=
          (cc_mul_assoc _ _ _).symm
  · rintro ⟨q, hq⟩
    refine ⟨qPolyScale c q, ?_⟩
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
    intro z
    have hqz := congrArg (fun p => evalQPolyComplex p z) hq
    rw [evalQPolyComplex_normalise, evQ_mul] at hqz
    rw [evalQPolyComplex_normalise, evQ_scale, evQ_mul, evQ_scale, hqz]
    exact (cc_mul_assoc _ _ _).symm

theorem qPolyDivides_makeMonic_right {d a : FmpqPoly} (hn : qPolyIsNormal a) :
    qPolyDivides d (qPolyMakeMonic a) ↔ qPolyDivides d a := by
  by_cases ha : a = []
  · subst ha; rfl
  · have hinv : (1 : Rat) / qPolyLead a ≠ 0 :=
      r_div_ne_zero r_one_ne_zero (qPolyLead_ne_zero hn ha)
    rw [qPolyMakeMonic_eq_scale hn ha]; exact qPolyDivides_scale_right hinv

theorem qPolyDivides_makeMonic_left {d a : FmpqPoly} (hn : qPolyIsNormal d) :
    qPolyDivides (qPolyMakeMonic d) a ↔ qPolyDivides d a := by
  by_cases hd : d = []
  · subst hd; rfl
  · have hinv : (1 : Rat) / qPolyLead d ≠ 0 :=
      r_div_ne_zero r_one_ne_zero (qPolyLead_ne_zero hn hd)
    rw [qPolyMakeMonic_eq_scale hn hd]; exact qPolyDivides_scale_left hinv

theorem qPolyDivides_self (a : FmpqPoly) : qPolyDivides a a := by
  refine ⟨[1], ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z; rw [evalQPolyComplex_normalise, evQ_mul, evalQPolyComplex_singleton]
  exact (cc_one_mul _).symm

theorem qPolyDivides_zero (a : FmpqPoly) : qPolyDivides a [] := by
  refine ⟨[], ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z; rw [evalQPolyComplex_normalise, evQ_mul, evalQPolyComplex_nil]
  exact (cc_zero_mul _).symm

theorem qPolyDivides_one (a : FmpqPoly) : qPolyDivides [1] a := by
  refine ⟨a, ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z; rw [evalQPolyComplex_normalise, evQ_mul, evalQPolyComplex_singleton]
  exact (cc_mul_one _).symm

theorem qPolyDivides_const_one {c a : FmpqPoly} (hc : qPolyIsNormal c) (hlen : c.length = 1) :
    qPolyDivides c a := by
  cases c with
  | nil => exact absurd hlen Nat.zero_ne_one
  | cons x xs =>
    cases xs with
    | cons _ _ =>
      exact absurd (Nat.succ.inj hlen) (Nat.succ_ne_zero _)
    | nil =>
      have hx : x ≠ 0 := qPolyIsNormal_last_ne_zero hc (List.cons_ne_nil _ _)
      have hsc : [x] = qPolyScale x [1] := by
        unfold qPolyScale
        simp only [List.map_cons, List.map_nil, Rat.mul_one, qPolyNormalise, hx, ↓reduceIte]
      rw [hsc, qPolyDivides_scale_left hx]
      exact qPolyDivides_one a

/-- Common divisors of `(r0, r1)` equal common divisors of `(r1, r2)` after Euclidean step. -/
theorem qPolyDivides_divrem_iff {q r r0 r1 d : FmpqPoly} (hdiv : qPolyDivremSpec q r r0 r1) :
    (qPolyDivides d r0 ∧ qPolyDivides d r1) ↔ (qPolyDivides d r1 ∧ qPolyDivides d r) := by
  rcases hdiv with ⟨_, _, _, _, heq⟩
  have hsub : qPolyNormalise r = qPolySub r0 (qPolyMul q r1) := by
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_sub _ _)
    intro z
    have hz := congrArg (fun p => evalQPolyComplex p z) heq
    rw [evalQPolyComplex_normalise, evQ_add, evQ_mul, evalQPolyComplex_normalise] at hz
    rw [evalQPolyComplex_normalise, evQ_sub, evQ_mul, hz]
    exact (cc_add_sub_cancel_left _ _).symm
  constructor
  · rintro ⟨hd0, hd1⟩
    refine ⟨hd1, ?_⟩
    have hmul : qPolyDivides d (qPolyMul q r1) := by
      rcases hd1 with ⟨u, hu⟩
      refine ⟨qPolyMul q u, ?_⟩
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
      intro z
      have huz := congrArg (fun p => evalQPolyComplex p z) hu
      rw [evalQPolyComplex_normalise, evQ_mul] at huz
      rw [evalQPolyComplex_normalise, evQ_mul, evQ_mul, evQ_mul, huz]
      exact (cc_mul_assoc _ _ _).symm
    rcases qPolyDivides_sub hd0 hmul with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [hsub, ← hw]
    exact qPolyIsNormal_sub _ _
  · rintro ⟨hd1, hdr⟩
    refine ⟨?_, hd1⟩
    have hmul : qPolyDivides d (qPolyMul q (qPolyNormalise r1)) := by
      rcases hd1 with ⟨u, hu⟩
      refine ⟨qPolyMul q u, ?_⟩
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
      intro z
      have huz := congrArg (fun p => evalQPolyComplex p z) hu
      rw [evalQPolyComplex_normalise, evQ_mul] at huz
      rw [evalQPolyComplex_normalise, evQ_mul, evalQPolyComplex_normalise, evQ_mul, evQ_mul, huz]
      exact (cc_mul_assoc _ _ _).symm
    rcases qPolyDivides_add hmul hdr with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [heq, ← hw]; exact qPolyIsNormal_add _ _

theorem qPolyIsGcd_of_common_div_zero {A B r0 : FmpqPoly} (hr0 : qPolyIsNormal r0) (hne : r0 ≠ [])
    (hiff : ∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔ qPolyDivides d r0) :
    qPolyIsGcd (qPolyMakeMonic r0) A B := by
  have hm := qPolyMakeMonic_isMonic hr0 hne
  refine ⟨hm.1, Or.inr hm, ?_, ?_, ?_⟩
  · exact ((hiff _).mpr ((qPolyDivides_makeMonic_left hr0).mpr (qPolyDivides_self r0))).1
  · exact ((hiff _).mpr ((qPolyDivides_makeMonic_left hr0).mpr (qPolyDivides_self r0))).2
  · intro d hdA hdB
    exact (qPolyDivides_makeMonic_right hr0).mpr ((hiff d).mp ⟨hdA, hdB⟩)

theorem qPolyIsGcd_of_const_r1 {A B r1 : FmpqPoly} (hr1 : qPolyIsNormal r1) (hlen : r1.length = 1)
    (hiff : ∀ d, (qPolyDivides d A ∧ qPolyDivides d B) → qPolyDivides d r1) :
    qPolyIsGcd qPolyOne A B := by
  have h1m : qPolyIsMonic qPolyOne := ⟨rfl, List.cons_ne_nil _ _, rfl⟩
  refine ⟨rfl, Or.inr h1m, qPolyDivides_one A, qPolyDivides_one B, fun d hdA hdB => ?_⟩
  rcases hiff d ⟨hdA, hdB⟩ with ⟨q, hq⟩
  cases r1 with
  | nil => exact absurd hlen Nat.zero_ne_one
  | cons x xs =>
    cases xs with
    | cons _ _ => exact absurd (Nat.succ.inj hlen) (Nat.succ_ne_zero _)
    | nil =>
      have hx : x ≠ 0 := qPolyIsNormal_last_ne_zero hr1 (List.cons_ne_nil _ _)
      refine ⟨qPolyScale ((1 : Rat) / x) q, ?_⟩
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
      intro z
      have hqz : CComplex.ofRat x = evalQPolyComplex q z * evalQPolyComplex d z := by
        have h := congrArg (fun p => evalQPolyComplex p z) hq
        rwa [evalQPolyComplex_normalise, evalQPolyComplex_singleton, evQ_mul] at h
      rw [evalQPolyComplex_normalise, evalQPolyComplex_one, evQ_mul, evQ_scale]
      calc (1 : CComplex)
          = CComplex.ofRat ((1 : Rat) / x) * CComplex.ofRat x := (cComplex_ofRat_inv_mul hx).symm
        _ = CComplex.ofRat ((1 : Rat) / x) * (evalQPolyComplex q z * evalQPolyComplex d z) := by
            rw [hqz]
        _ = (CComplex.ofRat ((1 : Rat) / x) * evalQPolyComplex q z) * evalQPolyComplex d z :=
            (cc_mul_assoc _ _ _).symm

/-- Length bound on `q` in `qPolyDivremSpec q r r0 r1`: `q = []` if `r0.length < r1.length`,
and `q.length ≤ r0.length - r1.length + 1` otherwise. -/
theorem qPolyDivrem_q_length {q r r0 r1 : FmpqPoly} (hr0 : qPolyIsNormal r0)
    (hr1 : qPolyIsNormal r1) (hdiv : qPolyDivremSpec q r r0 r1) :
    (r0.length < r1.length → q = [] ∧ r = r0) ∧
    (q = [] ∨ (r1.length ≤ r0.length ∧ q.length = r0.length - r1.length + 1)) := by
  rcases hdiv with ⟨hr1ne, hqNorm, hrNorm, hrDeg, hEq⟩
  rw [← hr1] at hr1ne hrDeg hEq
  rw [← hr0] at hEq
  have hqr : qPolyMul q r1 = qPolySub r0 r := by
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_sub _ _)
    intro z
    have hz := congrArg (fun p => evalQPolyComplex p z) hEq
    rw [evQ_add, evQ_mul] at hz
    rw [evQ_mul, evQ_sub, hz]
    exact (cc_add_sub_cancel_right _ _).symm
  have hsubL := qPolySub_length_le r0 r
  rw [← hqr] at hsubL
  have hqCase : q = [] ∨ (r1.length ≤ r0.length ∧ q.length = r0.length - r1.length + 1) := by
    by_cases hq0 : q = []
    · exact Or.inl hq0
    · right
      let dq := q.length - 1
      have hqL : q.length = dq + 1 := (Nat.sub_add_cancel (list_len_pos hq0)).symm
      have hr1Pos : 1 ≤ r1.length := list_len_pos hr1ne
      have hlenM : (qPolyMul q r1).length = dq + r1.length := by
        rw [qPolyMul_length_eq hqNorm hr1 hq0 hr1ne, hqL,
          Nat.add_right_comm dq 1 r1.length, Nat.add_sub_cancel]
      have hlt : r.length < r1.length := by
        rcases hrDeg with rfl | h
        · exact hr1Pos
        · exact h
      have hltM : r.length < dq + r1.length := Nat.lt_of_lt_of_le hlt (Nat.le_add_left _ _)
      rw [hlenM] at hsubL
      have hle1 : dq + r1.length ≤ r0.length := by
        rcases Nat.le_total r0.length r.length with h | h
        · rw [Nat.max_eq_right h] at hsubL
          exact absurd hsubL (Nat.not_le.mpr hltM)
        · rwa [Nat.max_eq_left h] at hsubL
      have hr0_ge : r1.length ≤ r0.length := Nat.le_trans (Nat.le_add_left _ _) hle1
      have haddL := qPolyAdd_length_le (qPolyMul q r1) r
      rw [← hEq, hlenM, Nat.max_eq_left (Nat.le_of_lt hltM)] at haddL
      have heqL : dq + r1.length = r0.length := Nat.le_antisymm hle1 haddL
      exact ⟨hr0_ge, by rw [hqL, ← heqL, Nat.add_sub_cancel]⟩
  refine ⟨fun hlt => ?_, hqCase⟩
  have hq0 : q = [] := by
    rcases hqCase with h | ⟨hle, _⟩
    · exact h
    · exact absurd hlt (Nat.not_lt.mpr hle)
  refine ⟨hq0, ?_⟩
  rw [hq0] at hEq
  have h0 : qPolyAdd (qPolyMul [] r1) r = r := by
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) hrNorm
    intro z; rw [evQ_add, evQ_mul, evalQPolyComplex_nil, cc_zero_mul, cc_zero_add]
  rw [h0] at hEq; exact hEq.symm

private theorem cc_bezout_step {s0 t0 s1 t1 q A B r0 r1 r2 : CComplex}
    (h0 : s0 * A + t0 * B = r0) (h1 : s1 * A + t1 * B = r1) (he : r0 = q * r1 + r2) :
    (s0 - q * s1) * A + (t0 - q * t1) * B = r2 := by
  rw [cc_sub_mul, cc_sub_mul, cc_sub_eq, cc_sub_eq, cc_add_swap2,
    cc_mul_assoc q s1 A, cc_mul_assoc q t1 B, ← cc_neg_add, ← cc_mul_add, ← cc_sub_eq,
    h0, h1, he, cc_add_sub_cancel_left]

private theorem qPolyXgcd_mul_deg {q u r0 r1 : FmpqPoly} {M : Nat}
    (hqNorm : qPolyIsNormal q) (huNorm : qPolyIsNormal u)
    (hqCase : q = [] ∨ (r1.length ≤ r0.length ∧ q.length = r0.length - r1.length + 1))
    (huDeg : u = [] ∨ u.length + r0.length ≤ M + 1) :
    qPolyMul q u = [] ∨ (qPolyMul q u).length + r1.length ≤ M + 1 := by
  rcases hqCase with rfl | ⟨hle, hql⟩
  · exact Or.inl rfl
  · by_cases hu0 : u = []
    · subst hu0; exact Or.inl (qPolyMul_nil_right q)
    · rcases huDeg with h | hul
      · exact absurd h hu0
      · right
        have hqne : q ≠ [] := fun h => by
          rw [h] at hql; exact Nat.zero_ne_add_one _ hql
        have hml := qPolyMul_length_le q u hqNorm huNorm
        simp only [hqne, hu0, or_self, ↓reduceIte] at hml
        have h1 : (qPolyMul q u).length + r1.length ≤
            (q.length + u.length - 1) + r1.length := Nat.add_le_add_right hml r1.length
        rw [hql, Nat.add_right_comm _ 1 u.length, Nat.add_sub_cancel,
          Nat.add_right_comm _ u.length r1.length, Nat.sub_add_cancel hle,
          Nat.add_comm r0.length u.length] at h1
        exact Nat.le_trans h1 hul

private theorem qPolyXgcd_sub_deg {u0 v r1 : FmpqPoly} {M : Nat}
    (h0 : u0 = [] ∨ u0.length + r1.length ≤ M + 1)
    (h1 : v = [] ∨ v.length + r1.length ≤ M + 1) :
    qPolySub u0 v = [] ∨ (qPolySub u0 v).length + r1.length ≤ M + 1 := by
  have hsub := qPolySub_length_le u0 v
  rcases h0 with rfl | h0 <;> rcases h1 with rfl | h1
  · exact Or.inl rfl
  · right
    rw [List.length_nil, Nat.zero_max] at hsub
    exact Nat.le_trans (Nat.add_le_add_right hsub _) h1
  · right
    rw [List.length_nil, Nat.max_zero] at hsub
    exact Nat.le_trans (Nat.add_le_add_right hsub _) h0
  · right
    rcases Nat.le_total u0.length v.length with h | h
    · rw [Nat.max_eq_right h] at hsub
      exact Nat.le_trans (Nat.add_le_add_right hsub _) h1
    · rw [Nat.max_eq_left h] at hsub
      exact Nat.le_trans (Nat.add_le_add_right hsub _) h0

/-- Extended Euclidean step: preserves Bézout identities, common divisors, and exact degree
bounds ensuring zero arena reallocation inside `fmpq_poly_xgcd`. -/
theorem qPolyXgcd_step {A B r0 r1 r2 s0 s1 t0 t1 q : FmpqPoly}
    (_hA : qPolyIsNormal A) (_hB : qPolyIsNormal B) (_hAne : A ≠ []) (_hBne : B ≠ [])
    (hr0 : qPolyIsNormal r0) (hr1 : qPolyIsNormal r1) (_hr1ne : r1 ≠ [])
    (_hs0 : qPolyIsNormal s0) (hs1 : qPolyIsNormal s1)
    (_ht0 : qPolyIsNormal t0) (ht1 : qPolyIsNormal t1)
    (hdiv : qPolyDivremSpec q r2 r0 r1)
    (hbez0 : qPolyAdd (qPolyMul s0 A) (qPolyMul t0 B) = r0)
    (hbez1 : qPolyAdd (qPolyMul s1 A) (qPolyMul t1 B) = r1)
    (hcd : ∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔ (qPolyDivides d r0 ∧ qPolyDivides d r1))
    (hs0Deg : s0 = [] ∨ s0.length + r1.length ≤ B.length + 1)
    (hs1Deg : s1 = [] ∨ s1.length + r0.length ≤ B.length + 1)
    (ht0Deg : t0 = [] ∨ t0.length + r1.length ≤ A.length + 1)
    (ht1Deg : t1 = [] ∨ t1.length + r0.length ≤ A.length + 1) :
    let s2 := qPolySub s0 (qPolyMul q s1)
    let t2 := qPolySub t0 (qPolyMul q t1)
    qPolyAdd (qPolyMul s2 A) (qPolyMul t2 B) = r2 ∧
    (∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔ (qPolyDivides d r1 ∧ qPolyDivides d r2)) ∧
    (s1 = [] ∨ s1.length + r2.length ≤ B.length + 1) ∧
    (s2 = [] ∨ s2.length + r1.length ≤ B.length + 1) ∧
    (t1 = [] ∨ t1.length + r2.length ≤ A.length + 1) ∧
    (t2 = [] ∨ t2.length + r1.length ≤ A.length + 1) ∧
    (qPolyMul q s1).length ≤ B.length + 1 ∧
    (qPolyMul q t1).length ≤ A.length + 1 := by
  intro s2 t2
  have hqLen := qPolyDivrem_q_length hr0 hr1 hdiv
  have hcd2 : ∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔
      (qPolyDivides d r1 ∧ qPolyDivides d r2) :=
    fun d => (hcd d).trans (qPolyDivides_divrem_iff hdiv)
  rcases hdiv with ⟨_, hqNorm, hr2Norm, hr2Deg, hEq⟩
  rw [← hr1] at hr2Deg hEq
  rw [← hr0] at hEq
  have hbez2 : qPolyAdd (qPolyMul s2 A) (qPolyMul t2 B) = r2 := by
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) hr2Norm
    intro z
    have h0z := congrArg (fun p => evalQPolyComplex p z) hbez0
    have h1z := congrArg (fun p => evalQPolyComplex p z) hbez1
    have hez := congrArg (fun p => evalQPolyComplex p z) hEq
    rw [evQ_add, evQ_mul, evQ_mul] at h0z h1z
    rw [evQ_add, evQ_mul] at hez
    rw [evQ_add, evQ_mul, evQ_mul]
    simp only [s2, t2, evQ_sub, evQ_mul]
    exact cc_bezout_step h0z h1z hez
  have hqs1 := qPolyXgcd_mul_deg hqNorm hs1 hqLen.2 hs1Deg
  have hqt1 := qPolyXgcd_mul_deg hqNorm ht1 hqLen.2 ht1Deg
  have hr2Le : r2.length ≤ r0.length := by
    by_cases hlt : r0.length < r1.length
    · rw [(hqLen.1 hlt).2]; exact Nat.le_refl _
    · rcases hr2Deg with rfl | h
      · exact Nat.zero_le _
      · exact Nat.le_trans (Nat.le_of_lt h) (Nat.le_of_not_lt hlt)
  exact ⟨hbez2, hcd2,
    hs1Deg.imp id fun h => Nat.le_trans (Nat.add_le_add_left hr2Le _) h,
    qPolyXgcd_sub_deg hs0Deg hqs1,
    ht1Deg.imp id fun h => Nat.le_trans (Nat.add_le_add_left hr2Le _) h,
    qPolyXgcd_sub_deg ht0Deg hqt1,
    hqs1.elim (fun h => h ▸ Nat.zero_le _) (fun h => Nat.le_trans (Nat.le_add_right _ _) h),
    hqt1.elim (fun h => h ▸ Nat.zero_le _) (fun h => Nat.le_trans (Nat.le_add_right _ _) h)⟩

/-- Final scaling of `(r0, s0, t0)` by `1 / lc(r0)` produces exact `qPolyXgcdSpec`. -/
theorem qPolyXgcd_finish {A B r0 s0 t0 : FmpqPoly}
    (hA : qPolyIsNormal A) (hB : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hr0 : qPolyIsNormal r0) (hr0ne : r0 ≠ [])
    (hbez : qPolyAdd (qPolyMul s0 A) (qPolyMul t0 B) = r0)
    (hcd : ∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔ qPolyDivides d r0) :
    let invLc := (1 : Rat) / qPolyLead r0
    let G := qPolyMakeMonic r0
    let S := qPolyScale invLc s0
    let T := qPolyScale invLc t0
    qPolyXgcdSpec G S T A B ∧ G.length ≤ min A.length B.length := by
  intro invLc G S T
  have hgcd : qPolyIsGcd G A B := qPolyIsGcd_of_common_div_zero hr0 hr0ne hcd
  have hbez' : qPolyAdd (qPolyMul S A) (qPolyMul T B) = G := by
    rw [show G = qPolyScale invLc r0 from qPolyMakeMonic_eq_scale hr0 hr0ne]
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) (qPolyIsNormal_scale _ _)
    intro z
    have hz := congrArg (fun p => evalQPolyComplex p z) hbez
    rw [evQ_add, evQ_mul, evQ_mul] at hz
    rw [evQ_add, evQ_mul, evQ_mul, evQ_scale, evQ_scale, evQ_scale, ← hz,
      cc_mul_add, cc_mul_assoc, cc_mul_assoc]
  have hlenA := qPolyDivides_length_le hgcd.1 hA hAne hgcd.2.2.1
  have hlenB := qPolyDivides_length_le hgcd.1 hB hBne hgcd.2.2.2.1
  exact ⟨⟨hgcd, qPolyIsNormal_scale _ _, qPolyIsNormal_scale _ _, hbez'⟩,
    Nat.le_min.mpr ⟨hlenA, hlenB⟩⟩

private theorem cc_invmod_alg {A B S T Q Inv : CComplex}
    (h1 : S * A + T * B = 1) (h2 : S = Q * B + Inv) :
    A * Inv = -(Q * A + T) * B + 1 := by
  have h3 : (Q * A + T) * B + A * Inv = 1 := by
    rw [h2, cc_add_mul] at h1
    rw [cc_add_mul, cc_mul_assoc Q A B, cc_mul_comm A B, ← cc_mul_assoc Q B A,
      cc_mul_comm A Inv, cc_add_assoc (Q * B * A), cc_add_comm (T * B), ← cc_add_assoc]
    exact h1
  rw [← cc_add_sub_cancel_left ((Q * A + T) * B) (A * Inv), h3,
    cc_sub_eq, cc_add_comm 1, cc_neg_mul]

/-- Modular inverse soundness from `fmpq_poly_xgcd` + `fmpq_poly_rem`. -/
theorem qPolyInvmod_of_xgcd {A B S T Q Inv : FmpqPoly}
    (hB : qPolyIsNormal B) (hBdeg : 1 < B.length)
    (hxgcd : qPolyXgcdSpec qPolyOne S T A B)
    (hdiv : qPolyDivremSpec Q Inv S B) :
    qPolyInvmodSpec Inv A B := by
  rcases hxgcd with ⟨_, _, _, hbez⟩
  rcases hdiv with ⟨hBne, _, hInvNorm, hInvDeg, hS⟩
  rw [← hB] at hBne hInvDeg hS
  refine ⟨by rwa [← hB], hInvNorm, by rwa [← hB], Or.inr ⟨by rwa [← hB], ?_⟩⟩
  refine ⟨qPolyNeg (qPolyAdd (qPolyMul Q A) T), ?_⟩
  rw [← hB]
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_add _ _)
  intro z
  have h1 := congrArg (fun p => evalQPolyComplex p z) hbez
  have h2 := congrArg (fun p => evalQPolyComplex p z) hS
  rw [evQ_add, evQ_mul, evQ_mul, evalQPolyComplex_one] at h1
  rw [evalQPolyComplex_normalise, evQ_add, evQ_mul] at h2
  rw [evQ_mul, evQ_add, evQ_mul, evQ_neg, evQ_add, evQ_mul, evalQPolyComplex_one]
  exact cc_invmod_alg h1 h2

end

end LeanQbe.T.Examples.Flint.Proofs
