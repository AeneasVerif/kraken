/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlgMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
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

public section

/-! ## 0. Small `Rat` / `Int` / `CComplex` Helpers (Zero-Mathlib) -/

theorem rat_intCast_natCast (n : Nat) : ((n : Int) : Rat) = ((n : Nat) : Rat) := rfl

theorem rat_intCast_inj {a b : Int} (h : (a : Rat) = (b : Rat)) : a = b := by
  have := congrArg Rat.num h
  simpa using this

theorem rat_natCast_inj {a b : Nat} (h : ((a : Nat) : Rat) = ((b : Nat) : Rat)) : a = b := by
  have hI : ((a : Int) : Rat) = ((b : Int) : Rat) := h
  have := rat_intCast_inj hI
  omega

theorem rat_intCast_ne_zero {a : Int} (ha : a ≠ 0) : (a : Rat) ≠ 0 :=
  fun h => ha (rat_intCast_inj h)

theorem rat_natCast_ne_zero {a : Nat} (ha : a ≠ 0) : ((a : Nat) : Rat) ≠ 0 :=
  fun h => ha (rat_natCast_inj h)

theorem rat_cast_div_ne_zero {c den : Int} (hc : c ≠ 0) (hd : den ≠ 0) :
    ((c : Rat) / (den : Rat)) ≠ 0 := by
  have hcR := rat_intCast_ne_zero hc
  have hdR := rat_intCast_ne_zero hd
  intro h; grind

theorem rat_div_eq_iff_int_mul {a b : Int} {d1 d2 : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2) :
    ((a : Rat) / ((d1 : Nat) : Rat) = (b : Rat) / ((d2 : Nat) : Rat)) ↔
      a * (d2 : Int) = b * (d1 : Int) := by
  have h1 : ((d1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  have h2 : ((d2 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  constructor
  · intro heq
    have hmul : (a : Rat) * ((d2 : Nat) : Rat) = (b : Rat) * ((d1 : Nat) : Rat) := by grind
    have hm : ((a * (d2 : Int) : Int) : Rat) = ((b * (d1 : Int) : Int) : Rat) := by
      rw [← rat_intCast_natCast d2, ← rat_intCast_natCast d1] at hmul
      grind
    exact rat_intCast_inj hm
  · intro heq
    have hcast : ((a * (d2 : Int) : Int) : Rat) = ((b * (d1 : Int) : Int) : Rat) :=
      congrArg _ heq
    have hmul : (a : Rat) * ((d2 : Nat) : Rat) = (b : Rat) * ((d1 : Nat) : Rat) := by
      rw [← rat_intCast_natCast d2, ← rat_intCast_natCast d1]; grind
    grind

theorem cComplex_ofRat_mul' (a b : Rat) :
    CComplex.ofRat a * CComplex.ofRat b = CComplex.ofRat (a * b) :=
  (CComplex.ofRat_mul a b).symm

theorem cComplex_ofRat_inv_mul {c : Rat} (hc : c ≠ 0) :
    CComplex.ofRat ((1 : Rat) / c) * CComplex.ofRat c = 1 := by
  rw [cComplex_ofRat_mul', show ((1 : Rat) / c) * c = 1 by grind]; rfl

theorem evalQPolyComplex_nil (z : CComplex) : evalQPolyComplex [] z = 0 := rfl

theorem evalQPolyComplex_singleton (c : Rat) (z : CComplex) :
    evalQPolyComplex [c] z = CComplex.ofRat c := by
  simp only [evalQPolyComplex, List.map_cons, List.map_nil, evalComplexPoly]
  change CComplex.ofRat c + z * 0 = CComplex.ofRat c
  grind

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
  have h1 : (1 : Rat) ≠ 0 := by decide
  simp [qPolyNormalise, h1]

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
        | succ j => have := ih j; rw [hq] at this; simpa using this
      · simp only [hc, ↓reduceIte]
        cases i with
        | zero => rfl
        | succ j => have := ih j; rw [hq] at this; simpa using this
    | cons d ds =>
      cases i with
      | zero => rfl
      | succ j => have := ih j; rw [hq] at this; simpa using this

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
  | nil => simp [qPolyNormalise]
  | cons c cs ih =>
    simp only [qPolyNormalise]
    cases hq : qPolyNormalise cs with
    | nil => by_cases hc : c = 0 <;> simp [hc]
    | cons d ds => rw [hq] at ih; simp only [List.length_cons] at ih ⊢; omega

theorem qPolyIsNormal_last_ne_zero {p : FmpqPoly} (hn : qPolyIsNormal p) (hne : p ≠ []) :
    p.getD (p.length - 1) 0 ≠ 0 := by
  induction p with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    cases cs with
    | nil =>
      intro hc; subst hc
      simp [qPolyIsNormal, qPolyNormalise] at hn
    | cons d ds =>
      have hncs : qPolyIsNormal (d :: ds) := by
        unfold qPolyIsNormal qPolyNormalise at hn ⊢
        cases hq : qPolyNormalise (d :: ds) with
        | nil => rw [hq] at hn; by_cases hc : c = 0 <;> simp [hc] at hn
        | cons u us => rw [hq] at hn; exact (List.cons.inj hn).2.trans hq.symm
      simpa using ih hncs (by simp)

theorem qPolyIsNormal_of_last_ne_zero {p : FmpqPoly}
    (h : p ≠ [] → p.getD (p.length - 1) 0 ≠ 0) : qPolyIsNormal p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil =>
      have hc : c ≠ 0 := by simpa using h (by simp)
      simp [qPolyIsNormal, qPolyNormalise, hc]
    | cons d ds =>
      have hcs : qPolyIsNormal (d :: ds) := ih (fun _ => by simpa using h (by simp))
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
      (cs.getD i 0 : Rat) / (den : Rat) := by
  by_cases hi : i < cs.length
  · rw [list_getD_lt (by simpa using hi), list_getD_lt hi, List.getElem_map]
  · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]
    change (0 : Rat) = (0 : Rat) / (den : Rat); grind

theorem qPolyDivMap_normal {cs : FmpzPoly} {den : Int} (hn : zPolyIsNormal cs) (hd : den ≠ 0) :
    qPolyIsNormal (cs.map fun c : Int => (c : Rat) / (den : Rat)) := by
  apply qPolyIsNormal_of_last_ne_zero
  intro hne
  have hcsNe : cs ≠ [] := by intro h; subst h; exact hne rfl
  simp only [List.length_map, qPolyDivMap_getD]
  exact rat_cast_div_ne_zero (zPolyIsNormal_last_ne_zero hn hcsNe) hd

theorem qPolyOfZPoly_eq_map {cs : FmpzPoly} {den : Nat} (hn : zPolyIsNormal cs) (hd : 0 < den) :
    qPolyOfZPoly cs den = cs.map fun c : Int => (c : Rat) / ((den : Nat) : Rat) := by
  unfold qPolyOfZPoly
  have hdI : (den : Int) ≠ 0 := by omega
  have hnorm := qPolyDivMap_normal hn hdI
  have hcast : (fun c : Int => (c : Rat) / ((den : Nat) : Rat)) =
      (fun c : Int => (c : Rat) / ((den : Int) : Rat)) := by
    funext c; rfl
  rw [hcast]
  exact hnorm.symm

theorem qPolyOfZPoly_length {cs : FmpzPoly} {den : Nat} (hn : zPolyIsNormal cs) (hd : 0 < den) :
    (qPolyOfZPoly cs den).length = cs.length := by
  rw [qPolyOfZPoly_eq_map hn hd, List.length_map]

theorem qPolyOfZPoly_getD (cs : FmpzPoly) (den : Nat) (i : Nat) :
    (qPolyOfZPoly cs den).getD i 0 = (cs.getD i 0 : Rat) / ((den : Nat) : Rat) := by
  unfold qPolyOfZPoly
  rw [qPolyNormalise_getD]
  have hcast : (fun c : Int => (c : Rat) / ((den : Nat) : Rat)) =
      (fun c : Int => (c : Rat) / ((den : Int) : Rat)) := by
    funext c; rfl
  rw [hcast, qPolyDivMap_getD]; rfl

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
  | zero =>
    change ((1 : Int) : Rat) / ((1 : Nat) : Rat) = (1 : Rat); grind
  | succ j =>
    change ((0 : Int) : Rat) / ((1 : Nat) : Rat) = (0 : Rat); grind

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
  simpa using h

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
    simpa [Nat.gcd_zero_left] using h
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
    exact Int.eq_of_mul_eq_mul_right (by omega : (d2 : Int) ≠ 0) hmi

/-! ## 3. Canonicalisation, Negation, Monic Scaling, & Fraction Scaling -/

theorem int_ediv_exact_nat {c : Int} {g : Nat} (hg : 0 < g) (hdvd : g ∣ c.natAbs) :
    c.ediv (g : Int) * (g : Int) = c := by
  have hdvdI : (g : Int) ∣ c := Int.ofNat_dvd_left.mpr hdvd
  rcases hdvdI with ⟨k, rfl⟩
  have hgnz : (g : Int) ≠ 0 := by omega
  have h1 : ((g : Int) * k).ediv (g : Int) = k := Int.mul_ediv_cancel_left k hgnz
  rw [h1, Int.mul_comm]

theorem zPolyContent_div_exact {cs : FmpzPoly} {g : Nat} (hg : 0 < g)
    (hdvd : ∀ c ∈ cs, g ∣ c.natAbs) :
    zPolyContent (cs.map fun c => c.ediv (g : Int)) * g = zPolyContent cs := by
  have hmap : (cs.map fun c => c.ediv (g : Int)).map (· * (g : Int)) = cs := by
    apply List.ext_getElem (by simp)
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
  have hgPos : 0 < g := Nat.pos_of_ne_zero (fun h0 =>
    (by omega : den ≠ 0) ((Nat.gcd_eq_zero_iff.mp h0).2))
  have hgDvdDen : g ∣ den := Nat.gcd_dvd_right _ _
  have hgDvdCont : g ∣ zPolyContent cs := Nat.gcd_dvd_left _ _
  have hgDvdMem : ∀ c ∈ cs, g ∣ c.natAbs := fun c hc =>
    Nat.dvd_trans hgDvdCont (zPolyContent_dvd_mem hc)
  have hden'Pos : 0 < den' := Nat.div_pos (Nat.le_of_dvd hd hgDvdDen) hgPos
  have hden'Mul : den' * g = den := Nat.div_mul_cancel hgDvdDen
  have hcs'Ne : cs' ≠ [] := by intro h; exact hne (List.map_eq_nil_iff.mp h)
  have hcs'Norm : zPolyIsNormal cs' := by
    apply zPolyIsNormal_of_last_ne_zero
    right
    have hlast := zPolyIsNormal_last_ne_zero hn hne
    have hidx : cs.length - 1 < cs.length := by
      cases cs with | nil => exact absurd rfl hne | cons _ _ => simp
    have hmem : cs[cs.length - 1]'hidx ∈ cs := List.getElem_mem hidx
    have hget : cs'.getD (cs'.length - 1) 0 = (cs[cs.length - 1]'hidx).ediv (g : Int) := by
      have hidx' : cs'.length - 1 < cs'.length := by simp [cs']; omega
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
    · have hi' : i < cs'.length := by simp [cs', hi]
      have hget' : cs'.getD i 0 = (cs[i]'hi).ediv (g : Int) := by
        rw [list_getD_lt hi']; simp only [cs', List.getElem_map]
      rw [hget', list_getD_lt hi]
      have hmulC := int_ediv_exact_nat hgPos (hgDvdMem _ (List.getElem_mem hi))
      have hdenI : (den : Int) = (den' : Int) * (g : Int) := by
        have := congrArg (fun n : Nat => (n : Int)) hden'Mul.symm
        simpa using this
      rw [hdenI]
      calc (cs[i]'hi).ediv (g : Int) * ((den' : Int) * (g : Int))
          = ((cs[i]'hi).ediv (g : Int) * (g : Int)) * (den' : Int) := by grind
        _ = (cs[i]'hi) * (den' : Int) := by rw [hmulC]
    · rw [list_getD_eq_zero_of_le (by simp [cs']; omega),
          list_getD_eq_zero_of_le (by omega)]; simp
  exact ⟨hgPos, hden'Pos, hcs'Norm, hcs'Ne, hgcd1, hpoly⟩

theorem fmpq_poly_neg_raw (cs : FmpzPoly) (den : Int) :
    qPolyNormalise ((cs.map (- ·)).map fun c : Int => (c : Rat) / (den : Rat)) =
      qPolyNeg (qPolyNormalise (cs.map fun c : Int => (c : Rat) / (den : Rat))) := by
  apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_neg _)
  intro i
  unfold qPolyNeg
  rw [qPolyNormalise_getD, qPolyNormalise_getD, qPolyDivMap_getD]
  have h1 : (cs.map (- ·)).getD i 0 = -(cs.getD i 0) := by
    by_cases hi : i < cs.length
    · rw [list_getD_lt (by simpa using hi), list_getD_lt hi, List.getElem_map]
    · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]; rfl
  have h2 : ((qPolyNormalise (cs.map fun c : Int => (c : Rat) / (den : Rat))).map (- ·)).getD i 0 =
      -((qPolyNormalise (cs.map fun c : Int => (c : Rat) / (den : Rat))).getD i 0) := by
    by_cases hi : i < (qPolyNormalise (cs.map fun c : Int => (c : Rat) / (den : Rat))).length
    · rw [list_getD_lt (by simpa using hi), list_getD_lt hi, List.getElem_map]
    · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]; rfl
  rw [h1, h2, qPolyNormalise_getD, qPolyDivMap_getD]
  have hneg : ((-(cs.getD i 0) : Int) : Rat) = -((cs.getD i 0 : Int) : Rat) := by grind
  rw [hneg]; grind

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
    | cons a rest ih => simp [Int.natAbs_neg, ih]
  have hnorm : zPolyIsNormal cs' := by
    apply zPolyIsNormal_of_last_ne_zero
    by_cases hne : cs' = []
    · exact Or.inl hne
    · right
      have hcsNe : cs ≠ [] := by intro h; subst h; exact hne rfl
      have hlast := zPolyIsNormal_last_ne_zero hn hcsNe
      have hidx : cs.length - 1 < cs.length := by
        cases cs with | nil => exact absurd rfl hcsNe | cons _ _ => simp
      have hidx' : cs'.length - 1 < cs'.length := by simp [cs']; omega
      rw [list_getD_lt hidx']
      simp only [cs', List.length_map, List.getElem_map]
      rw [list_getD_lt hidx] at hlast
      omega
  refine ⟨hnorm, fun h => hz (List.map_eq_nil_iff.mp h),
    fun h => by rw [hcont]; exact hg (fun hc => h (by simp [cs', hc])), ?_⟩
  unfold qPolyOfZPoly
  have hcast : (fun c : Int => (c : Rat) / ((den : Nat) : Rat)) =
      (fun c : Int => (c : Rat) / ((den : Int) : Rat)) := by funext c; rfl
  rw [hcast]
  exact fmpq_poly_neg_raw cs (den : Int)

theorem fmpq_poly_neg_both_raw (cs : FmpzPoly) (den : Int) :
    qPolyNormalise ((cs.map (- ·)).map fun c : Int => (c : Rat) / ((-den : Int) : Rat)) =
      qPolyNormalise (cs.map fun c : Int => (c : Rat) / (den : Rat)) := by
  apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_normalise _)
  intro i
  rw [qPolyNormalise_getD, qPolyNormalise_getD, qPolyDivMap_getD, qPolyDivMap_getD]
  have h1 : (cs.map (- ·)).getD i 0 = -(cs.getD i 0) := by
    by_cases hi : i < cs.length
    · rw [list_getD_lt (by simpa using hi), list_getD_lt hi, List.getElem_map]
    · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]; rfl
  rw [h1]
  have hneg1 : ((-(cs.getD i 0) : Int) : Rat) = -((cs.getD i 0 : Int) : Rat) := by grind
  have hneg2 : ((-den : Int) : Rat) = -(den : Rat) := by grind
  rw [hneg1, hneg2]; grind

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
  have hmake : qPolyMakeMonic P = qPolyScale ((1 : Rat) / qPolyLead P) P := by
    unfold qPolyMakeMonic; rw [← hPnorm]
    cases hP : P with
    | nil => exact absurd hP hPne
    | cons _ _ => rfl
  rw [hmake, hPlead]
  apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_scale _ _)
  intro i
  rw [qPolyNormalise_getD, qPolyDivMap_getD, qPolyScale_getD, qPolyOfZPoly_getD]
  have hdR : ((den : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  have hlcR : (lc : Rat) ≠ 0 := rat_intCast_ne_zero hlc
  grind

theorem fmpq_poly_scale_frac_raw {cs : FmpzPoly} {den : Nat} {zn zd : Int}
    (hd : 0 < den) (hzd : zd ≠ 0) :
    ((den : Int) * zd ≠ 0) ∧
    qPolyNormalise ((cs.map (· * zn)).map fun c : Int =>
      (c : Rat) / (((den : Int) * zd : Int) : Rat)) =
      qPolyScale ((zn : Rat) / (zd : Rat)) (qPolyOfZPoly cs den) := by
  have hdI : (den : Int) ≠ 0 := by omega
  refine ⟨Int.mul_ne_zero hdI hzd, ?_⟩
  apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_scale _ _)
  intro i
  rw [qPolyNormalise_getD, qPolyDivMap_getD, qPolyScale_getD, qPolyOfZPoly_getD]
  have h1 : (cs.map (· * zn)).getD i 0 = cs.getD i 0 * zn := by
    by_cases hi : i < cs.length
    · rw [list_getD_lt (by simpa using hi), list_getD_lt hi, List.getElem_map]
    · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]; simp
  rw [h1]
  have hc1 : ((cs.getD i 0 * zn : Int) : Rat) = (cs.getD i 0 : Rat) * (zn : Rat) := by grind
  have hc2 : (((den : Int) * zd : Int) : Rat) = ((den : Nat) : Rat) * (zd : Rat) := by
    rw [← rat_intCast_natCast den]; grind
  rw [hc1, hc2]; grind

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
    Nat.pos_of_ne_zero (fun h => (by omega : da ≠ 0) (Nat.gcd_eq_zero_iff.mp h).1)
  have hda' : 0 < da / g := Nat.div_pos (Nat.le_of_dvd hda (Nat.gcd_dvd_left _ _)) hgPos
  have hdb' : 0 < db / g := Nat.div_pos (Nat.le_of_dvd hdb (Nat.gcd_dvd_right _ _)) hgPos
  have hnewPos : 0 < newDen := Nat.mul_pos hda' hdb
  have hdenA : newDen = da * (db / g) := by
    have h1 : (da / g) * g = da := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have h2 : (db / g) * g = db := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    calc newDen = (da / g) * ((db / g) * g) := by rw [h2]
      _ = ((da / g) * g) * (db / g) := by grind
      _ = da * (db / g) := by rw [h1]
  have hdenB : newDen = db * (da / g) := Nat.mul_comm _ _
  refine ⟨hnewPos, ?_⟩
  apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_add _ _)
  intro i
  rw [qPolyNormalise_getD, qPolyAdd_getD, qPolyOfZPoly_getD, qPolyOfZPoly_getD]
  have hcast : (csR.map fun c : Int => (c : Rat) / ((newDen : Nat) : Rat)).getD i 0 =
      (csR.getD i 0 : Rat) / ((newDen : Nat) : Rat) := by
    have hfn : (fun c : Int => (c : Rat) / ((newDen : Nat) : Rat)) =
        (fun c : Int => (c : Rat) / ((newDen : Int) : Rat)) := by funext c; rfl
    rw [hfn, qPolyDivMap_getD]; rfl
  rw [hcast]
  by_cases hi : i < csR.length
  · rw [hget i hi]
    have hda'R : ((da / g : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hdb'R : ((db / g : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hdaR : ((da : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hdbR : ((db : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hnewA : ((newDen : Nat) : Rat) = ((da : Nat) : Rat) * ((db / g : Nat) : Rat) := by
      rw [hdenA]; grind
    have hnewB : ((newDen : Nat) : Rat) = ((db : Nat) : Rat) * ((da / g : Nat) : Rat) := by
      rw [hdenB]; grind
    have hnum : ((csA.getD i 0 * ((db / g : Nat) : Int) +
        csB.getD i 0 * ((da / g : Nat) : Int) : Int) : Rat) =
        (csA.getD i 0 : Rat) * ((db / g : Nat) : Rat) +
        (csB.getD i 0 : Rat) * ((da / g : Nat) : Rat) := by
      rw [← rat_intCast_natCast (db / g), ← rat_intCast_natCast (da / g)]; grind
    rw [hnum]; grind
  · rw [list_getD_eq_zero_of_le (by omega),
        list_getD_eq_zero_of_le (by omega),
        list_getD_eq_zero_of_le (by omega)]
    change (0 : Rat) / ((newDen : Nat) : Rat) = (0 : Rat) / ((da : Nat) : Rat) +
      (0 : Rat) / ((db : Nat) : Rat)
    grind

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
  have hneg : qPolyOfZPoly (csB.map (- ·)) db = qPolyNeg (qPolyOfZPoly csB db) := by
    unfold qPolyOfZPoly
    have hfn : (fun c : Int => (c : Rat) / ((db : Nat) : Rat)) =
        (fun c : Int => (c : Rat) / ((db : Int) : Rat)) := by funext c; rfl
    rw [hfn]; exact fmpq_poly_neg_raw csB (db : Int)
  have hadd := fmpq_poly_add_raw (csA := csA) (csB := csB.map (- ·)) (csR := csR)
    hda hdb (by simpa using hlen) (fun i hi => by
      rw [hget i hi]
      have hb : (csB.map (- ·)).getD i 0 = -(csB.getD i 0) := by
        by_cases hib : i < csB.length
        · rw [list_getD_lt (by simpa using hib), list_getD_lt hib, List.getElem_map]
        · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]; rfl
      rw [hb]; grind)
  refine ⟨hadd.1, ?_⟩
  rw [hadd.2, hneg]; rfl

theorem evalQPolyComplex_divMap (cs : FmpzPoly) (den : Int) (z : CComplex) :
    evalQPolyComplex (qPolyNormalise (cs.map fun c : Int => (c : Rat) / (den : Rat))) z =
      CComplex.ofRat ((1 : Rat) / (den : Rat)) * evalZPolyComplex cs z := by
  have hsc : qPolyNormalise (cs.map fun c : Int => (c : Rat) / (den : Rat)) =
      qPolyScale ((1 : Rat) / (den : Rat)) (zPolyToQ cs) := by
    apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_scale _ _)
    intro i
    rw [qPolyNormalise_getD, qPolyDivMap_getD, qPolyScale_getD]
    have hz : (zPolyToQ cs).getD i 0 = (cs.getD i 0 : Rat) := by
      unfold zPolyToQ
      by_cases hi : i < cs.length
      · rw [list_getD_lt (by simpa using hi), list_getD_lt hi, List.getElem_map]
      · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]; rfl
    rw [hz]; grind
  rw [hsc, evalQPolyComplex_scale, evalZPolyComplex_eq_evalQPolyComplex]; rfl

theorem evalQPolyComplex_ofZPoly (cs : FmpzPoly) (den : Nat) (z : CComplex) :
    evalQPolyComplex (qPolyOfZPoly cs den) z =
      CComplex.ofRat ((1 : Rat) / ((den : Int) : Rat)) * evalZPolyComplex cs z := by
  unfold qPolyOfZPoly
  have hfn : (fun c : Int => (c : Rat) / ((den : Nat) : Rat)) =
      (fun c : Int => (c : Rat) / ((den : Int) : Rat)) := by funext c; rfl
  rw [hfn]; exact evalQPolyComplex_divMap cs (den : Int) z

theorem fmpq_poly_mul_raw {csA csB : FmpzPoly} {da db : Nat} {csR : FmpzPoly}
    (hda : 0 < da) (hdb : 0 < db) (_hA : csA ≠ []) (_hB : csB ≠ [])
    (hlen : csR.length = csA.length + csB.length - 1)
    (hget : ∀ k, k < csR.length →
      csR.getD k 0 = intSum (fun i => csA.getD i 0 * csB.getD (k - i) 0) (k + 1)) :
    0 < da * db ∧
    qPolyNormalise (csR.map fun c : Int => (c : Rat) / (((da * db : Nat) : Int) : Rat)) =
      qPolyMul (qPolyOfZPoly csA da) (qPolyOfZPoly csB db) := by
  have hpos : 0 < da * db := Nat.mul_pos hda hdb
  refine ⟨hpos, ?_⟩
  have hmulZ : zPolyNormalise csR = zPolyMul csA csB := by
    apply zPoly_eq_of_normal_getD (zPolyIsNormal_normalise _) (zPolyIsNormal_mul _ _)
    intro k
    rw [zPolyNormalise_getD, zPolyMul_getD]
    by_cases hk : k < csR.length
    · rw [hget k hk]
    · rw [list_getD_eq_zero_of_le (by omega)]
      symm
      rw [intSum_congr (g := fun _ => 0) (fun i _ => by
        by_cases hia : i < csA.length
        · have hib : csB.length ≤ k - i := by omega
          rw [list_getD_eq_zero_of_le hib, Int.mul_zero]
        · rw [list_getD_eq_zero_of_le (by omega), Int.zero_mul]), intSum_zero]
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z
  rw [evalQPolyComplex_divMap]
  have hnormEval : evalZPolyComplex csR z = evalZPolyComplex (zPolyMul csA csB) z := by
    rw [← evalZPolyComplex_normalise csR, hmulZ]
  rw [hnormEval, evalZPolyComplex_mul, evalQPolyComplex_mul,
      evalQPolyComplex_ofZPoly, evalQPolyComplex_ofZPoly]
  have hrat : ((1 : Rat) / (((da * db : Nat) : Int) : Rat)) =
      ((1 : Rat) / ((da : Int) : Rat)) * ((1 : Rat) / ((db : Int) : Rat)) := by
    have hmulCast : (((da * db : Nat) : Int) : Rat) = ((da : Int) : Rat) * ((db : Int) : Rat) := by
      have : ((da * db : Nat) : Int) = (da : Int) * (db : Int) := by omega
      rw [this]; grind
    rw [hmulCast]; grind
  rw [hrat, ← cComplex_ofRat_mul']
  change (CComplex.ofRat (1 / ↑↑da) * CComplex.ofRat (1 / ↑↑db)) *
      (evalZPolyComplex csA z * evalZPolyComplex csB z) =
    (CComplex.ofRat (1 / ↑↑da) * evalZPolyComplex csA z) *
      (CComplex.ofRat (1 / ↑↑db) * evalZPolyComplex csB z)
  grind

/-! ## 5. Scaled Pseudo-Division to Exact `qPolyDivremSpec` -/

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
  have hqRel : zPolyNormalise qNew = zPolyAdd (zPolyScale lb qOld) (zPolyShift k [c]) := by
    apply zPoly_eq_of_normal_getD (zPolyIsNormal_normalise _) (zPolyIsNormal_add _ _)
    intro i
    rw [zPolyNormalise_getD, hqNew i, zPolyAdd_getD, zPolyScale_getD]
    have hsh : (zPolyShift k [c]).getD i 0 = if i = k then c else 0 := by
      unfold zPolyShift
      by_cases hik : i < k
      · rw [list_getD_lt (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_replicate]
        simp [show i ≠ k by omega]
      · by_cases heq : i = k
        · subst heq
          rw [list_getD_lt (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [list_getD_eq_zero_of_le (by simp; omega)]
          simp [heq]
    rw [hsh]
    by_cases heq : i = k
    · subst heq; rw [hLoQOld i (Nat.le_refl i)]; simp
    · by_cases hgt : k < i
      · simp only [heq, hgt, ↓reduceIte, lb, Int.mul_comm, Int.add_zero]
      · rw [hLoQOld i (by omega)]; simp only [heq, hgt, ↓reduceIte, Int.mul_zero, Int.add_zero]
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
          simpa [zPolyToQ] using evalQPolyComplex_singleton (c : Rat) w
        rw [hsc1]; grind
      rw [h1, zPolyNormalise_getD]
      unfold zPolyShift
      by_cases hik : i < k
      · rw [list_getD_lt (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_replicate]
        simp [show ¬ k ≤ i by omega]
      · have hle : k ≤ i := by omega
        simp only [hle, ↓reduceIte]
        by_cases hlen : i - k < (zPolyScale c csB).length
        · rw [list_getD_lt (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate]
          rw [← list_getD_lt hlen, zPolyScale_getD]
        · rw [list_getD_eq_zero_of_le (by simp; omega)]
          have h0 : (zPolyScale c csB).getD (i - k) 0 = 0 := list_getD_eq_zero_of_le (by omega)
          rw [zPolyScale_getD] at h0; exact h0.symm
    rw [hmul]
    by_cases hik : i < k
    · simp only [hik, show ¬ k ≤ i by omega, ↓reduceIte, lb]; grind
    · by_cases hmid : i < k + csB.length - 1
      · simp only [hik, hmid, show k ≤ i by omega, ↓reduceIte, lb]; grind
      · by_cases htop : i = k + csB.length - 1
        · subst htop
          have hsub : k + csB.length - 1 - k = csB.length - 1 := by omega
          have hgeK : k ≤ k + csB.length - 1 := by
            cases csB with | nil => exact absurd rfl _hB | cons _ _ => simp
          simp only [hik, hmid, hgeK, ↓reduceIte, hsub, lb]
          rw [← hc]; grind
        · have hbi : csB.getD (i - k) 0 = 0 := list_getD_eq_zero_of_le (by omega)
          have hwi : wOld.getD i 0 = 0 := hHiOld i (by omega)
          simp only [hik, hmid, show k ≤ i by omega, ↓reduceIte]
          rw [hbi, hwi]; grind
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
  have hpow : (polyIntPow lb (steps + 1) : Rat) = (lb : Rat) * (polyIntPow lb steps : Rat) := by
    change ((lb * polyIntPow lb steps : Int) : Rat) = _; grind
  rw [hpow, ← cComplex_ofRat_mul']
  calc CComplex.ofRat (lb : Rat) * CComplex.ofRat (polyIntPow lb steps : Rat) *
        evalZPolyComplex csA z
      = CComplex.ofRat (lb : Rat) *
          (CComplex.ofRat (polyIntPow lb steps : Rat) * evalZPolyComplex csA z) := by grind
    _ = CComplex.ofRat (lb : Rat) *
          (evalZPolyComplex qOld z * evalZPolyComplex csB z + evalZPolyComplex wOld z) := by
            rw [hInvZ]
    _ = (CComplex.ofRat (lb : Rat) * evalZPolyComplex qOld z +
          evalZPolyComplex (zPolyShift k [c]) z) * evalZPolyComplex csB z +
        (CComplex.ofRat (lb : Rat) * evalZPolyComplex wOld z -
          evalZPolyComplex (zPolyShift k [c]) z * evalZPolyComplex csB z) := by grind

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
  have hsd : scaleDen ≠ 0 := Int.mul_ne_zero hpowNz (by omega)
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
        exact hlast (by change (0 : Rat) / (scaleDen : Rat) = 0; grind)
      rw [qPolyOfZPoly_length hnB hdb]
      have hRpPos : 1 ≤ Rp.length := by
        cases hRp : Rp with | nil => exact absurd hRp h0 | cons _ _ => simp
      omega
  refine ⟨by rwa [← hBnorm], qPolyIsNormal_normalise _, qPolyIsNormal_normalise _,
    by rwa [← hBnorm], ?_⟩
  rw [← hBnorm]
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_add _ _)
  intro z
  rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_normalise,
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
    rw [hmap]; grind
  have hRev : evalQPolyComplex Rp z =
      CComplex.ofRat ((1 : Rat) / (scaleDen : Rat)) * evalZPolyComplex w z :=
    evalQPolyComplex_divMap w scaleDen z
  rw [hQev, hRev]
  have hInvZ := congrArg (fun p => evalZPolyComplex p z) hInv
  rw [evalZPolyComplex_scale, evalZPolyComplex_add, evalZPolyComplex_mul] at hInvZ
  have hdbR : ((db : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (by omega)
  have hpowR : (polyIntPow lb steps : Rat) ≠ 0 := rat_intCast_ne_zero hpowNz
  have hdaR : ((da : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (by omega)
  have hsdR : (scaleDen : Rat) = (polyIntPow lb steps : Rat) * ((da : Int) : Rat) := by
    simp only [scaleDen]; grind
  have hc1 : CComplex.ofRat ((db : Int) : Rat) *
      CComplex.ofRat ((1 : Rat) / ((db : Int) : Rat)) = 1 := by
    rw [cComplex_ofRat_mul', show ((db : Int) : Rat) * ((1 : Rat) / ((db : Int) : Rat)) = 1 by
      grind]; rfl
  have hc2 : CComplex.ofRat ((1 : Rat) / (scaleDen : Rat)) *
      CComplex.ofRat (polyIntPow lb steps : Rat) =
      CComplex.ofRat ((1 : Rat) / ((da : Int) : Rat)) := by
    rw [cComplex_ofRat_mul']; congr 1; rw [hsdR]; grind
  change CComplex.ofRat (1 / ↑↑da) * evalZPolyComplex csA z =
    CComplex.ofRat (1 / ↑scaleDen) * CComplex.ofRat ↑↑db * evalZPolyComplex qbuf z *
      (CComplex.ofRat (1 / ↑↑db) * evalZPolyComplex csB z) +
      CComplex.ofRat (1 / ↑scaleDen) * evalZPolyComplex w z
  calc CComplex.ofRat ((1 : Rat) / ((da : Int) : Rat)) * evalZPolyComplex csA z
      = CComplex.ofRat ((1 : Rat) / (scaleDen : Rat)) *
          (CComplex.ofRat (polyIntPow lb steps : Rat) * evalZPolyComplex csA z) := by
            rw [← hc2]; grind
    _ = CComplex.ofRat ((1 : Rat) / (scaleDen : Rat)) *
          (evalZPolyComplex qbuf z * evalZPolyComplex csB z + evalZPolyComplex w z) := by
            rw [hInvZ]
    _ = CComplex.ofRat ((1 : Rat) / (scaleDen : Rat)) * CComplex.ofRat ((db : Int) : Rat) *
          evalZPolyComplex qbuf z *
          (CComplex.ofRat ((1 : Rat) / ((db : Int) : Rat)) * evalZPolyComplex csB z) +
        CComplex.ofRat ((1 : Rat) / (scaleDen : Rat)) * evalZPolyComplex w z := by
          have : CComplex.ofRat ((1 : Rat) / (scaleDen : Rat)) * CComplex.ofRat ((db : Int) : Rat) *
              evalZPolyComplex qbuf z *
              (CComplex.ofRat ((1 : Rat) / ((db : Int) : Rat)) * evalZPolyComplex csB z) =
              CComplex.ofRat ((1 : Rat) / (scaleDen : Rat)) *
              (CComplex.ofRat ((db : Int) : Rat) *
                CComplex.ofRat ((1 : Rat) / ((db : Int) : Rat))) *
              (evalZPolyComplex qbuf z * evalZPolyComplex csB z) := by grind
          rw [this, hc1]; grind

/-! ## 6. Euclidean GCD, Extended Euclidean Bézout + Degree Bounds, & Modular Inverse -/

theorem qPolyMulRaw_getD (p r : FmpqPoly) (k : Nat) :
    (qPolyMulRaw p r).getD k 0 = polyRatSum (fun i => p.getD i 0 * r.getD (k - i) 0) (k + 1) := by
  induction p generalizing k with
  | nil =>
    simp only [qPolyMulRaw, List.getD_nil]; symm
    rw [polyRatSum_congr (g := fun _ => 0) (fun _ _ => by simp), polyRatSum_zero]
  | cons x xs ih =>
    simp only [qPolyMulRaw]
    have hadd : ∀ u v i, (qPolyAddRaw u v).getD i 0 = u.getD i 0 + v.getD i 0 := by
      intro u v i; rw [← qPolyNormalise_getD]; exact qPolyAdd_getD u v i
    rw [hadd]
    have hmap : ∀ (l : FmpqPoly) m, (l.map (x * ·)).getD m 0 = x * l.getD m 0 := by
      intro l; induction l with
      | nil => intro m; simp
      | cons y ys ihy => intro m; cases m with | zero => simp | succ j => simpa using ihy j
    rw [hmap]
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, Nat.sub_zero, polyRatSum]
      change x * r.getD 0 0 + 0 = 0 + x * r.getD 0 0; grind
    | succ j =>
      simp only [List.getD_cons_succ, ih j]
      have hsh : ∀ (f : Nat → Rat) n,
          f 0 + polyRatSum (fun i => f (i + 1)) n = polyRatSum f (n + 1) := by
        intro f n; induction n with
        | zero => simp only [polyRatSum]; grind
        | succ t iht =>
          change f 0 + (polyRatSum (fun i => f (i + 1)) t + f (t + 1)) =
            polyRatSum f (t + 1) + f (t + 1)
          rw [← iht]; grind
      rw [← hsh (fun i => (x :: xs).getD i 0 * r.getD (j + 1 - i) 0) (j + 1)]
      congr 1; apply polyRatSum_congr; intro i _; simp [Nat.succ_sub_succ_eq_sub]

theorem qPolyMul_getD (p r : FmpqPoly) (k : Nat) :
    (qPolyMul p r).getD k 0 = polyRatSum (fun i => p.getD i 0 * r.getD (k - i) 0) (k + 1) := by
  unfold qPolyMul; rw [qPolyNormalise_getD, qPolyMulRaw_getD]

theorem qPolyMul_length_eq {a b : FmpqPoly} (ha : qPolyIsNormal a) (hb : qPolyIsNormal b)
    (hane : a ≠ []) (hbne : b ≠ []) :
    (qPolyMul a b).length = a.length + b.length - 1 := by
  have haPos : 1 ≤ a.length := by cases a with | nil => exact absurd rfl hane | cons _ _ => simp
  have hbPos : 1 ≤ b.length := by cases b with | nil => exact absurd rfl hbne | cons _ _ => simp
  have htop : (qPolyMul a b).getD (a.length + b.length - 2) 0 ≠ 0 := by
    rw [qPolyMul_getD]
    rw [polyRatSum_single _ (by omega : a.length - 1 < a.length + b.length - 2 + 1)]
    · have hsub : a.length + b.length - 2 - (a.length - 1) = b.length - 1 := by omega
      rw [hsub]
      intro h0
      have h1 := qPolyIsNormal_last_ne_zero ha hane
      have h2 := qPolyIsNormal_last_ne_zero hb hbne
      grind
    · intro i _ hneI
      by_cases hlt : i < a.length - 1
      · rw [list_getD_eq_zero_of_le (by omega : b.length ≤ a.length + b.length - 2 - i)]; simp
      · rw [list_getD_eq_zero_of_le (by omega : a.length ≤ i)]; simp
  have hge : a.length + b.length - 1 ≤ (qPolyMul a b).length := by
    apply Nat.le_of_not_gt
    intro hlt
    exact htop (list_getD_eq_zero_of_le (by omega))
  have hle : (qPolyMul a b).length ≤ a.length + b.length - 1 := by
    apply Nat.le_of_not_gt
    intro hgt
    have hne : qPolyMul a b ≠ [] := by intro h; rw [h] at hgt; simp at hgt
    have hlast := qPolyIsNormal_last_ne_zero (qPolyIsNormal_mul a b) hne
    rw [qPolyMul_getD] at hlast
    have h0 : polyRatSum (fun i => a.getD i 0 * b.getD ((qPolyMul a b).length - 1 - i) 0)
        ((qPolyMul a b).length - 1 + 1) = 0 := by
      rw [polyRatSum_congr (g := fun _ => 0) (fun i _ => by
        by_cases hia : i < a.length
        · rw [list_getD_eq_zero_of_le (by omega : b.length ≤ (qPolyMul a b).length - 1 - i)]; simp
        · rw [list_getD_eq_zero_of_le (by omega)]; simp), polyRatSum_zero]
    exact hlast h0
  omega

theorem qPolyMul_length_le (a b : FmpqPoly) (ha : qPolyIsNormal a) (hb : qPolyIsNormal b) :
    (qPolyMul a b).length ≤ if a = [] ∨ b = [] then 0 else a.length + b.length - 1 := by
  by_cases ha0 : a = []
  · subst ha0; simp [qPolyMul, qPolyMulRaw, qPolyNormalise]
  by_cases hb0 : b = []
  · subst hb0
    have h0 : qPolyMul a [] = [] := by
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
      intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_nil]; simp only [cMul_eq]; grind
    simp [h0]
  simp only [ha0, hb0, or_self, ↓reduceIte]
  rw [qPolyMul_length_eq ha hb ha0 hb0]
  exact Nat.le_refl _

theorem qPolyAdd_length_le (a b : FmpqPoly) : (qPolyAdd a b).length ≤ max a.length b.length := by
  have hraw : ∀ u v : FmpqPoly, (qPolyAddRaw u v).length = max u.length v.length := by
    intro u; induction u with
    | nil => intro v; simp [qPolyAddRaw]
    | cons x xs ih =>
      intro v; cases v with
      | nil => simp [qPolyAddRaw]
      | cons y ys => simp [qPolyAddRaw, ih ys]
  unfold qPolyAdd
  exact Nat.le_trans (qPolyNormalise_length_le _) (by rw [hraw]; exact Nat.le_refl _)

theorem qPolySub_length_le (a b : FmpqPoly) : (qPolySub a b).length ≤ max a.length b.length := by
  unfold qPolySub qPolyNeg
  have h := qPolyAdd_length_le a (qPolyNormalise (b.map (- ·)))
  have h2 := qPolyNormalise_length_le (b.map (- ·))
  simp only [List.length_map] at h2
  omega

theorem qPolyDivides_length_le {d a : FmpqPoly} (hd : qPolyIsNormal d) (ha : qPolyIsNormal a)
    (hane : a ≠ []) (hdvd : qPolyDivides d a) : d.length ≤ a.length := by
  rcases hdvd with ⟨q, hq⟩
  rw [← ha] at hq
  have hdne : d ≠ [] := by
    intro h; subst h
    have hm : qPolyMul q [] = [] := by
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
      intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_nil]; simp only [cMul_eq]; grind
    rw [hm] at hq; exact hane hq
  have hqne : qPolyNormalise q ≠ [] := by
    intro h
    have hm : qPolyMul q d = [] := by
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
      intro z; rw [evalQPolyComplex_mul, ← evalQPolyComplex_normalise q, h, evalQPolyComplex_nil]
      simp only [cMul_eq]; grind
    rw [hm] at hq; exact hane hq
  have hmul : a = qPolyMul (qPolyNormalise q) d := by
    rw [hq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
    intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_normalise]
  have hlen := qPolyMul_length_eq (qPolyIsNormal_normalise q) hd hqne hdne
  rw [← hmul] at hlen
  have hqPos : 1 ≤ (qPolyNormalise q).length := by
    cases h1 : qPolyNormalise q with | nil => exact absurd h1 hqne | cons _ _ => simp
  omega

theorem qPolyMakeMonic_isMonic {a : FmpqPoly} (hn : qPolyIsNormal a) (hne : a ≠ []) :
    qPolyIsMonic (qPolyMakeMonic a) := by
  have hlc : qPolyLead a ≠ 0 := qPolyLead_ne_zero hn hne
  have hm : qPolyMakeMonic a = qPolyScale ((1 : Rat) / qPolyLead a) a := by
    unfold qPolyMakeMonic; rw [← hn]
    cases a with | nil => exact absurd rfl hne | cons _ _ => rfl
  have hlen : (qPolyMakeMonic a).length = a.length := by
    rw [hm]; unfold qPolyScale
    have hnorm : qPolyIsNormal (a.map fun x => ((1 : Rat) / qPolyLead a) * x) := by
      apply qPolyIsNormal_of_last_ne_zero; intro _
      have hidx : a.length - 1 < a.length := by
        cases a with | nil => exact absurd rfl hne | cons _ _ => simp
      have hidx' : (a.map fun x => ((1 : Rat) / qPolyLead a) * x).length - 1 <
          (a.map fun x => ((1 : Rat) / qPolyLead a) * x).length := by simp; omega
      rw [list_getD_lt hidx']
      simp only [List.length_map, List.getElem_map]
      have haL : a[a.length - 1]'hidx = qPolyLead a := by
        rw [qPolyLead_eq_getD hn hne, list_getD_lt hidx]
      rw [haL]; grind
    rw [← hnorm, List.length_map]
  have hne' : qPolyMakeMonic a ≠ [] := fun h => by
    rw [h] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
  refine ⟨by rw [hm]; exact qPolyIsNormal_scale _ _, hne', ?_⟩
  rw [qPolyLead_eq_getD (by rw [hm]; exact qPolyIsNormal_scale _ _) hne', hlen, hm,
      qPolyScale_getD, ← qPolyLead_eq_getD hn hne]
  grind

theorem qPolyDivides_scale_left {c : Rat} (hc : c ≠ 0) {d a : FmpqPoly} :
    qPolyDivides (qPolyScale c d) a ↔ qPolyDivides d a := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨qPolyScale c q, ?_⟩
    rw [hq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
    intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_scale,
                 evalQPolyComplex_scale]; grind
  · rintro ⟨q, hq⟩
    refine ⟨qPolyScale ((1 : Rat) / c) q, ?_⟩
    rw [hq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
    intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_scale,
                 evalQPolyComplex_scale]
    have hinv := cComplex_ofRat_inv_mul hc
    change evalQPolyComplex q z * evalQPolyComplex d z =
      (CComplex.ofRat (1 / c) * evalQPolyComplex q z) *
        (CComplex.ofRat c * evalQPolyComplex d z)
    calc evalQPolyComplex q z * evalQPolyComplex d z
        = (CComplex.ofRat ((1 : Rat) / c) * CComplex.ofRat c) *
            (evalQPolyComplex q z * evalQPolyComplex d z) := by rw [hinv]; grind
      _ = CComplex.ofRat ((1 : Rat) / c) * evalQPolyComplex q z *
            (CComplex.ofRat c * evalQPolyComplex d z) := by grind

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
      rw [evalQPolyComplex_normalise, evalQPolyComplex_scale, evalQPolyComplex_mul] at h
      exact h
    rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_scale]
    have hinv := cComplex_ofRat_inv_mul hc
    change evalQPolyComplex a z =
      (CComplex.ofRat (1 / c) * evalQPolyComplex q z) * evalQPolyComplex d z
    calc evalQPolyComplex a z
        = (CComplex.ofRat ((1 : Rat) / c) * CComplex.ofRat c) * evalQPolyComplex a z := by
            rw [hinv]; grind
      _ = CComplex.ofRat ((1 : Rat) / c) * (CComplex.ofRat c * evalQPolyComplex a z) := by grind
      _ = CComplex.ofRat ((1 : Rat) / c) * (evalQPolyComplex q z * evalQPolyComplex d z) := by
            rw [hqz]
      _ = CComplex.ofRat ((1 : Rat) / c) * evalQPolyComplex q z * evalQPolyComplex d z := by grind
  · rintro ⟨q, hq⟩
    refine ⟨qPolyScale c q, ?_⟩
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
    intro z
    have hqz := congrArg (fun p => evalQPolyComplex p z) hq
    rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at hqz
    rw [evalQPolyComplex_normalise, evalQPolyComplex_scale, evalQPolyComplex_mul,
        evalQPolyComplex_scale, hqz]; grind

theorem qPolyDivides_makeMonic_right {d a : FmpqPoly} (hn : qPolyIsNormal a) :
    qPolyDivides d (qPolyMakeMonic a) ↔ qPolyDivides d a := by
  by_cases ha : a = []
  · subst ha; simp [qPolyMakeMonic, qPolyNormalise]
  · have hlc : qPolyLead a ≠ 0 := qPolyLead_ne_zero hn ha
    have hinv : (1 : Rat) / qPolyLead a ≠ 0 := by grind
    have hm : qPolyMakeMonic a = qPolyScale ((1 : Rat) / qPolyLead a) a := by
      unfold qPolyMakeMonic; rw [← hn]
      cases a with | nil => exact absurd rfl ha | cons _ _ => rfl
    rw [hm]; exact qPolyDivides_scale_right hinv

theorem qPolyDivides_makeMonic_left {d a : FmpqPoly} (hn : qPolyIsNormal d) :
    qPolyDivides (qPolyMakeMonic d) a ↔ qPolyDivides d a := by
  by_cases hd : d = []
  · subst hd; simp [qPolyMakeMonic, qPolyNormalise]
  · have hlc : qPolyLead d ≠ 0 := qPolyLead_ne_zero hn hd
    have hinv : (1 : Rat) / qPolyLead d ≠ 0 := by grind
    have hm : qPolyMakeMonic d = qPolyScale ((1 : Rat) / qPolyLead d) d := by
      unfold qPolyMakeMonic; rw [← hn]
      cases d with | nil => exact absurd rfl hd | cons _ _ => rfl
    rw [hm]; exact qPolyDivides_scale_left hinv

theorem qPolyDivides_self (a : FmpqPoly) : qPolyDivides a a := by
  refine ⟨[1], ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z; rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_singleton]
  change evalQPolyComplex a z = 1 * evalQPolyComplex a z; grind

theorem qPolyDivides_zero (a : FmpqPoly) : qPolyDivides a [] := by
  refine ⟨[], ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z; rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_nil]
  change (0 : CComplex) = 0 * evalQPolyComplex a z; grind

theorem qPolyDivides_one (a : FmpqPoly) : qPolyDivides [1] a := by
  refine ⟨a, ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z; rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_singleton]
  change evalQPolyComplex a z = evalQPolyComplex a z * 1; grind

theorem qPolyDivides_const_one {c a : FmpqPoly} (hc : qPolyIsNormal c) (hlen : c.length = 1) :
    qPolyDivides c a := by
  cases c with
  | nil => simp at hlen
  | cons x xs =>
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      have hx : x ≠ 0 := by simpa using qPolyIsNormal_last_ne_zero hc (by simp)
      have hsc : [x] = qPolyScale x [1] := by
        unfold qPolyScale; simp [qPolyNormalise, hx]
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
    rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_mul,
        evalQPolyComplex_normalise] at hz
    rw [evalQPolyComplex_normalise, evalQPolyComplex_sub, evalQPolyComplex_mul, hz]; grind
  constructor
  · rintro ⟨hd0, hd1⟩
    refine ⟨hd1, ?_⟩
    have hmul : qPolyDivides d (qPolyMul q r1) := by
      rcases hd1 with ⟨u, hu⟩
      refine ⟨qPolyMul q u, ?_⟩
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
      intro z
      have huz := congrArg (fun p => evalQPolyComplex p z) hu
      rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at huz
      rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul,
          evalQPolyComplex_mul, huz]; grind
    have hs := qPolyDivides_sub hd0 hmul
    rcases hs with ⟨w, hw⟩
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
      rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at huz
      rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_normalise,
          evalQPolyComplex_mul, evalQPolyComplex_mul, huz]; grind
    have ha := qPolyDivides_add hmul hdr
    rcases ha with ⟨w, hw⟩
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
  have h1m : qPolyIsMonic qPolyOne := ⟨rfl, by simp [qPolyOne], rfl⟩
  refine ⟨rfl, Or.inr h1m, qPolyDivides_one A, qPolyDivides_one B, fun d hdA hdB => ?_⟩
  have hdr1 := hiff d ⟨hdA, hdB⟩
  rcases hdr1 with ⟨q, hq⟩
  cases r1 with
  | nil => simp at hlen
  | cons x xs =>
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      have hx : x ≠ 0 := by simpa using qPolyIsNormal_last_ne_zero hr1 (by simp)
      refine ⟨qPolyScale ((1 : Rat) / x) q, ?_⟩
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
      intro z
      have hqz : CComplex.ofRat x = evalQPolyComplex q z * evalQPolyComplex d z := by
        have h := congrArg (fun p => evalQPolyComplex p z) hq
        rw [evalQPolyComplex_normalise, evalQPolyComplex_singleton, evalQPolyComplex_mul] at h
        exact h
      rw [evalQPolyComplex_normalise, evalQPolyComplex_one, evalQPolyComplex_mul,
          evalQPolyComplex_scale]
      have hinv := cComplex_ofRat_inv_mul hx
      change 1 = (CComplex.ofRat (1 / x) * evalQPolyComplex q z) * evalQPolyComplex d z
      calc (1 : CComplex) = CComplex.ofRat ((1 : Rat) / x) * CComplex.ofRat x := hinv.symm
        _ = CComplex.ofRat ((1 : Rat) / x) * (evalQPolyComplex q z * evalQPolyComplex d z) := by
              rw [hqz]
        _ = (CComplex.ofRat ((1 : Rat) / x) * evalQPolyComplex q z) * evalQPolyComplex d z := by
              grind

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
    rw [evalQPolyComplex_add, evalQPolyComplex_mul] at hz
    rw [evalQPolyComplex_mul, evalQPolyComplex_sub, hz]; grind
  have hsubL := qPolySub_length_le r0 r
  rw [← hqr] at hsubL
  have hqCase : q = [] ∨ (r1.length ≤ r0.length ∧ q.length = r0.length - r1.length + 1) := by
    by_cases hq0 : q = []
    · exact Or.inl hq0
    · right
      have hlenM := qPolyMul_length_eq hqNorm hr1 hq0 hr1ne
      have hqPos : 1 ≤ q.length := by cases q with | nil => exact absurd rfl hq0 | cons _ _ => simp
      have hr1Pos : 1 ≤ r1.length := by
        cases r1 with | nil => exact absurd rfl hr1ne | cons _ _ => simp
      have hlt : r.length < r1.length := by
        rcases hrDeg with rfl | h
        · simp; omega
        · exact h
      have hr0_ge : r1.length ≤ r0.length := by omega
      have haddL := qPolyAdd_length_le (qPolyMul q r1) r
      rw [← hEq] at haddL
      omega
  refine ⟨fun hlt => ?_, hqCase⟩
  have hq0 : q = [] := by rcases hqCase with h | ⟨hle, _⟩; exact h; omega
  refine ⟨hq0, ?_⟩
  rw [hq0] at hEq
  have h0 : qPolyAdd (qPolyMul [] r1) r = r := by
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) hrNorm
    intro z; rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_nil]; grind
  rw [h0] at hEq; exact hEq.symm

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
  have ⟨hqLt, hqCase⟩ := qPolyDivrem_q_length hr0 hr1 hdiv
  rcases hdiv with ⟨_, hqNorm, hr2Norm, hr2Deg, hEq⟩
  rw [← hr1] at hr2Deg hEq
  rw [← hr0] at hEq
  have hbez2 : qPolyAdd (qPolyMul s2 A) (qPolyMul t2 B) = r2 := by
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) hr2Norm
    intro z
    have h0z := congrArg (fun p => evalQPolyComplex p z) hbez0
    have h1z := congrArg (fun p => evalQPolyComplex p z) hbez1
    have hez := congrArg (fun p => evalQPolyComplex p z) hEq
    rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul] at h0z h1z
    rw [evalQPolyComplex_add, evalQPolyComplex_mul] at hez
    rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul]
    simp only [s2, t2, evalQPolyComplex_sub, evalQPolyComplex_mul]
    grind
  have hcd2 : ∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔
      (qPolyDivides d r1 ∧ qPolyDivides d r2) :=
    fun d => (hcd d).trans (qPolyDivides_divrem_iff ⟨by rwa [← hr1], hqNorm, hr2Norm,
      by rwa [← hr1], by rw [← hr0, ← hr1]; exact hEq⟩)
  have hqs1 : qPolyMul q s1 = [] ∨ (qPolyMul q s1).length + r1.length ≤ B.length + 1 := by
    rcases hqCase with hq0 | ⟨hle, hql⟩
    · left; subst hq0; simp [qPolyMul, qPolyMulRaw, qPolyNormalise]
    · by_cases hs10 : s1 = []
      · left; subst hs10
        apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
        intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_nil]; simp only [cMul_eq]; grind
      · rcases hs1Deg with h | hs1l
        · exact absurd h hs10
        · right
          have hqne : q ≠ [] := by intro h; rw [h] at hql; simp at hql
          have hml := qPolyMul_length_le q s1 hqNorm hs1
          simp only [hqne, hs10, or_self, ↓reduceIte] at hml
          omega
  have hqt1 : qPolyMul q t1 = [] ∨ (qPolyMul q t1).length + r1.length ≤ A.length + 1 := by
    rcases hqCase with hq0 | ⟨hle, hql⟩
    · left; subst hq0; simp [qPolyMul, qPolyMulRaw, qPolyNormalise]
    · by_cases ht10 : t1 = []
      · left; subst ht10
        apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
        intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_nil]; simp only [cMul_eq]; grind
      · rcases ht1Deg with h | ht1l
        · exact absurd h ht10
        · right
          have hqne : q ≠ [] := by intro h; rw [h] at hql; simp at hql
          have hml := qPolyMul_length_le q t1 hqNorm ht1
          simp only [hqne, ht10, or_self, ↓reduceIte] at hml
          omega
  have hs2Deg : s2 = [] ∨ s2.length + r1.length ≤ B.length + 1 := by
    have hsub := qPolySub_length_le s0 (qPolyMul q s1)
    rcases hs0Deg with h0 | h0 <;> rcases hqs1 with h1 | h1
    · left; simp only [s2, h0, h1]; rfl
    · right; dsimp only [s2]; rw [h0] at hsub ⊢; simp at hsub; omega
    · right; dsimp only [s2]; rw [h1] at hsub ⊢; simp at hsub; omega
    · right; dsimp only [s2]; omega
  have ht2Deg : t2 = [] ∨ t2.length + r1.length ≤ A.length + 1 := by
    have hsub := qPolySub_length_le t0 (qPolyMul q t1)
    rcases ht0Deg with h0 | h0 <;> rcases hqt1 with h1 | h1
    · left; simp only [t2, h0, h1]; rfl
    · right; dsimp only [t2]; rw [h0] at hsub ⊢; simp at hsub; omega
    · right; dsimp only [t2]; rw [h1] at hsub ⊢; simp at hsub; omega
    · right; dsimp only [t2]; omega
  have hr2Le : r2.length ≤ r0.length := by
    by_cases hlt : r0.length < r1.length
    · rw [(hqLt hlt).2]; exact Nat.le_refl _
    · rcases hr2Deg with rfl | h
      · simp
      · omega
  have hs1Next : s1 = [] ∨ s1.length + r2.length ≤ B.length + 1 :=
    hs1Deg.imp id (fun h => by omega)
  have ht1Next : t1 = [] ∨ t1.length + r2.length ≤ A.length + 1 :=
    ht1Deg.imp id (fun h => by omega)
  refine ⟨hbez2, hcd2, hs1Next, hs2Deg, ht1Next, ht2Deg, ?_, ?_⟩
  · rcases hqs1 with h | h
    · rw [h]; simp
    · omega
  · rcases hqt1 with h | h
    · rw [h]; simp
    · omega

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
  have hGsc : G = qPolyScale invLc r0 := by
    unfold G qPolyMakeMonic; rw [← hr0]
    cases r0 with | nil => exact absurd rfl hr0ne | cons _ _ => rfl
  have hbez' : qPolyAdd (qPolyMul S A) (qPolyMul T B) = G := by
    rw [hGsc]
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) (qPolyIsNormal_scale _ _)
    intro z
    have hz := congrArg (fun p => evalQPolyComplex p z) hbez
    rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul] at hz
    rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
        evalQPolyComplex_scale, evalQPolyComplex_scale, evalQPolyComplex_scale, ← hz]; grind
  have hlenA := qPolyDivides_length_le hgcd.1 hA hAne hgcd.2.2.1
  have hlenB := qPolyDivides_length_le hgcd.1 hB hBne hgcd.2.2.2.1
  exact ⟨⟨hgcd, qPolyIsNormal_scale _ _, qPolyIsNormal_scale _ _, hbez'⟩,
    Nat.le_min.mpr ⟨hlenA, hlenB⟩⟩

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
  rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
      evalQPolyComplex_one] at h1
  rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_mul] at h2
  rw [evalQPolyComplex_mul, evalQPolyComplex_add, evalQPolyComplex_mul,
      evalQPolyComplex_neg, evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_one]
  simp only [cAdd_eq, cMul_eq] at h1 h2 ⊢
  grind

end

end LeanQbe.T.Examples.Flint.Proofs
