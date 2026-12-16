/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Proofs.QqbarMath
public import LeanQbe.T.Examples.Flint.Proofs.MatrixCharpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarNewtonMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Mathematical Foundations for FLINT `fmpz_poly` (`Flint/Proofs/FmpzPolyMath.lean`)

Zero-Mathlib, `<= std3`, `0`-`sorry` algebra backing all 36 functions in
`Flint/Src/FmpzPoly.lean`:
1. Normalization, `getD` coefficient laws, `Z[x]` ring laws, derivative, inflation, & Horner.
2. Content, primitive part, **Gauss's Lemma** (`zPolyContent_mul`), exact divisibility, & PRS GCD.
3. **Ring-theoretic modular GCD degree bound** (`modular_gcd_deg_bound` — works over arbitrary
   `Z/pZ` with `p > 1`, zero primality or CRT proof required!) and check-the-witness GCD soundness.
4. Euclidean `Q[x]` GCD/Bézout, monic division, & **cyclotomic polynomial family existence** +
   FLINT prime-inflation identities (`cyclotomicPhi_family`, `cyclotomicPhi_mul_rad`).
5. Sylvester resultant homogeneity, skew-symmetry, pseudo-remainder reduction, & subresultant
   rational loop invariant (`subresultant_step_inv`).
6. Pure-integer **Newton–Girard power sums**, companion-matrix Cayley–Hamilton, integer-matrix
   `charpoly` integrality, `mulmod_monic` matrix evaluation, & composed-pow / composed-op root
   preservation linking directly to `QqbarNewtonMath`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

/-! ## 1. `intSum`, Normalization, `getD`, `zPolyToQ`, & `Z[x]` Ring Laws -/

@[expose] public section

/-- Exact integer sum `∑_{k < n} f k`. -/
def intSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSum f n + f n

/-- Embed `FmpzPoly` (`Z[x]`) into `FmpqPoly` (`Q[x]`). -/
def zPolyToQ (p : FmpzPoly) : FmpqPoly :=
  p.map (fun c : Int => (c : Rat))

/-- Multiply polynomial `p` by `x^n` (prepend `n` zeros). -/
def zPolyShift (n : Nat) (p : FmpzPoly) : FmpzPoly :=
  List.replicate n 0 ++ p

/-- Monic predicate for `FmpzPoly`: normalized, nonzero, leading coefficient `= 1`. -/
def zPolyIsMonic (p : FmpzPoly) : Prop :=
  zPolyIsNormal p ∧ p ≠ [] ∧ zPolyLead p = 1

/-- Primitive predicate for `FmpzPoly`: normalized, nonzero, content `= 1`, positive lead. -/
def zPolyIsPrimitive (p : FmpzPoly) : Prop :=
  zPolyIsNormal p ∧ p ≠ [] ∧ zPolyContent p = 1 ∧ 0 < zPolyLead p

/-- Coefficientwise congruence `a ≡ b (mod p)` in `(Z/pZ)[x]`. -/
def zPolyModCongr (p : Nat) (a b : FmpzPoly) : Prop :=
  ∀ i : Nat, (a.getD i 0).emod (p : Int) = (b.getD i 0).emod (p : Int)

/-- Structural fuel-indexed helper for `zPolyPowerSum` (avoids WF `_unsafe_rec`). -/
def zPolyPowerSumAux (p : FmpzPoly) : Nat → Nat → Int
  | 0, _ => ((p.length - 1 : Nat) : Int)
  | _, 0 => ((p.length - 1 : Nat) : Int)
  | fuel + 1, k + 1 =>
    let d := p.length - 1
    let jLim := min k d
    let s := intSum (fun j => p.getD (d - (j + 1)) 0 * zPolyPowerSumAux p fuel (k - j)) jLim
    let extra : Int := if k + 1 ≤ d then ((k + 1 : Nat) : Int) * p.getD (d - (k + 1)) 0 else 0
    Int.neg (s + extra)

/-- Pure-integer Newton–Girard power-sum sequence `p_k` of a monic integer polynomial `p`
matching `fmpz_poly_power_sums_naive` verbatim. -/
def zPolyPowerSum (p : FmpzPoly) (k : Nat) : Int :=
  zPolyPowerSumAux p k k

end

public section

theorem intSum_congr {f g : Nat → Int} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    intSum f n = intSum g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [intSum]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

private theorem zPolyPowerSumAux_ge (p : FmpzPoly) :
    ∀ fuel₁ fuel₂ k, k ≤ fuel₁ → k ≤ fuel₂ →
      zPolyPowerSumAux p fuel₁ k = zPolyPowerSumAux p fuel₂ k
  | 0, _, 0, _, _ => by cases ‹Nat› <;> rfl
  | fuel₁ + 1, 0, 0, _, _ => rfl
  | fuel₁ + 1, fuel₂ + 1, 0, _, _ => rfl
  | 0, _, _ + 1, h1, _ => absurd h1 (by omega)
  | _ + 1, 0, _ + 1, _, h2 => absurd h2 (by omega)
  | fuel₁ + 1, fuel₂ + 1, k + 1, h1, h2 => by
    simp only [zPolyPowerSumAux]
    congr 2
    apply intSum_congr; intro j _
    rw [zPolyPowerSumAux_ge p fuel₁ fuel₂ (k - j) (by omega) (by omega)]

theorem zPolyPowerSum_zero (p : FmpzPoly) :
    zPolyPowerSum p 0 = ((p.length - 1 : Nat) : Int) := rfl

theorem zPolyPowerSum_succ (p : FmpzPoly) (k : Nat) :
    zPolyPowerSum p (k + 1) =
      let d := p.length - 1
      let jLim := min k d
      let s := intSum (fun j => p.getD (d - (j + 1)) 0 * zPolyPowerSum p (k - j)) jLim
      let extra : Int := if k + 1 ≤ d then ((k + 1 : Nat) : Int) * p.getD (d - (k + 1)) 0 else 0
      Int.neg (s + extra) := by
  simp only [zPolyPowerSum, zPolyPowerSumAux]
  congr 2
  apply intSum_congr; intro j _
  rw [zPolyPowerSumAux_ge p k (k - j) (k - j) (Nat.sub_le k j) (Nat.le_refl _)]

theorem intSum_zero (n : Nat) : intSum (fun _ => (0 : Int)) n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [intSum, ih]; omega

theorem intSum_add (f g : Nat → Int) (n : Nat) :
    intSum (fun k => f k + g k) n = intSum f n + intSum g n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [intSum, ih]; omega

theorem intSum_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    c * intSum f n = intSum (fun k => c * f k) n := by
  induction n with
  | zero => simp [intSum]
  | succ m ih => simp only [intSum, Int.mul_add, ih]

theorem intSum_mul_right (f : Nat → Int) (c : Int) (n : Nat) :
    intSum f n * c = intSum (fun k => f k * c) n := by
  induction n with
  | zero => simp [intSum]
  | succ m ih => simp only [intSum, Int.add_mul, ih]

theorem intSum_of_zero_above {f : Nat → Int} {m n : Nat} (hmn : m ≤ n)
    (hz : ∀ k, m ≤ k → k < n → f k = 0) :
    intSum f n = intSum f m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ t ih =>
    by_cases hmt : m ≤ t
    · simp only [intSum, hz t hmt (by omega), Int.add_zero]
      exact ih hmt (fun k hk1 hk2 => hz k hk1 (by omega))
    · have : t + 1 = m := by omega
      rw [this]

theorem intSum_cast_rat (f : Nat → Int) (n : Nat) :
    (intSum f n : Rat) = polyRatSum (fun k => (f k : Rat)) n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [intSum, polyRatSum, Rat.intCast_add, ih]

private theorem int_add_emod (a b m : Int) : (a + b).emod m = (a.emod m + b.emod m).emod m :=
  Int.add_emod a b m

private theorem int_sub_emod (a b m : Int) : (a - b).emod m = (a.emod m - b.emod m).emod m :=
  Int.sub_emod a b m

private theorem int_mul_emod (a b m : Int) : (a * b).emod m = (a.emod m * b.emod m).emod m :=
  Int.mul_emod a b m

private theorem int_emod_emod (a m : Int) : (a.emod m).emod m = a.emod m :=
  Int.emod_emod a m

private theorem int_zero_emod (m : Int) : (0 : Int).emod m = 0 :=
  Int.zero_emod m

theorem intSum_emod (f : Nat → Int) (n : Nat) (p : Int) :
    (intSum f n).emod p = (intSum (fun k => (f k).emod p) n).emod p := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [intSum]
    rw [int_add_emod, ih, int_add_emod (intSum (fun k => (f k).emod p) m),
      int_emod_emod]

theorem intSum_dvd {d : Int} {f : Nat → Int} {n : Nat} (h : ∀ k, k < n → d ∣ f k) :
    d ∣ intSum f n := by
  induction n with
  | zero => exact Int.dvd_zero d
  | succ m ih =>
    exact Int.dvd_add (ih fun k hk => h k (by omega)) (h m (by omega))

theorem intSum_single (f : Nat → Int) {n idx : Nat} (hi : idx < n)
    (hz : ∀ k, k < n → k ≠ idx → f k = 0) :
    intSum f n = f idx := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [intSum]
    by_cases hm : idx = m
    · subst hm
      have h0 : intSum f idx = 0 := by
        rw [intSum_congr (g := fun _ => 0) (fun k hk => hz k (by omega) (by omega)), intSum_zero]
      rw [h0, Int.zero_add]
    · rw [hz m (by omega) (Ne.symm hm), Int.add_zero]
      exact ih (by omega) (fun k hk hne => hz k (by omega) hne)

theorem list_getD_eq_zero_of_le {α : Type} [Inhabited α] {l : List α} {d : α} {i : Nat}
    (hi : l.length ≤ i) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; rfl

theorem list_getD_lt {α : Type} {l : List α} {d : α} {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem polyLastD_eq_getD {α : Type} (l : List α) (d : α) (hne : l ≠ []) :
    polyLastD l d = l.getD (l.length - 1) d := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs => simpa [polyLastD] using ih (by simp)

theorem polyIntPow_eq_pow (a : Int) (n : Nat) : polyIntPow a n = a ^ n := by
  induction n with
  | zero => simp [polyIntPow]
  | succ k ih => rw [polyIntPow, ih, Int.pow_succ, Int.mul_comm]

theorem zPolyNormalise_getD (p : FmpzPoly) (i : Nat) :
    (zPolyNormalise p).getD i 0 = p.getD i 0 := by
  induction p generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [zPolyNormalise]
    cases hq : zPolyNormalise cs with
    | nil =>
      by_cases hc : c = 0
      · subst hc; simp only [↓reduceIte]
        cases i with
        | zero => rfl
        | succ j =>
          have := ih j; rw [hq] at this; simpa using this
      · simp only [hc, ↓reduceIte]
        cases i with
        | zero => rfl
        | succ j =>
          have := ih j; rw [hq] at this; simpa using this
    | cons d ds =>
      cases i with
      | zero => rfl
      | succ j =>
        have := ih j; rw [hq] at this; simpa using this

theorem zPolyNormalise_length_le (p : FmpzPoly) : (zPolyNormalise p).length ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    simp only [zPolyNormalise]
    cases hq : zPolyNormalise cs with
    | nil => by_cases hc : c = 0 <;> simp [hc]
    | cons d ds => rw [hq] at ih; simp only [List.length_cons] at ih ⊢; omega

theorem zPolyNormalise_idemp (p : FmpzPoly) :
    zPolyNormalise (zPolyNormalise p) = zPolyNormalise p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [zPolyNormalise]
    cases hq : zPolyNormalise cs with
    | nil =>
      by_cases hc : c = 0
      · simp [hc, zPolyNormalise]
      · simp [hc, zPolyNormalise]
    | cons d ds =>
      rw [hq] at ih
      unfold zPolyNormalise
      rw [ih]

theorem zPolyIsNormal_normalise (p : FmpzPoly) : zPolyIsNormal (zPolyNormalise p) :=
  (zPolyNormalise_idemp p).symm

theorem zPolyIsNormal_last_ne_zero {p : FmpzPoly} (hn : zPolyIsNormal p) (hne : p ≠ []) :
    p.getD (p.length - 1) 0 ≠ 0 := by
  induction p with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    cases cs with
    | nil =>
      intro hc; subst hc
      simp [zPolyIsNormal, zPolyNormalise] at hn
    | cons d ds =>
      have hncs : zPolyIsNormal (d :: ds) := by
        unfold zPolyIsNormal zPolyNormalise at hn ⊢
        cases hq : zPolyNormalise (d :: ds) with
        | nil =>
          rw [hq] at hn
          by_cases hc : c = 0 <;> simp [hc] at hn
        | cons u us =>
          rw [hq] at hn
          exact (List.cons.inj hn).2.trans hq.symm
      simpa using ih hncs (by simp)

theorem zPolyIsNormal_of_last_ne_zero {p : FmpzPoly}
    (h : p = [] ∨ p.getD (p.length - 1) 0 ≠ 0) : zPolyIsNormal p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    rcases h with h0 | hlast
    · exact absurd h0 (by simp)
    · cases cs with
      | nil =>
        have hc : c ≠ 0 := by simpa using hlast
        simp [zPolyIsNormal, zPolyNormalise, hc]
      | cons d ds =>
        have hcs : zPolyIsNormal (d :: ds) := ih (Or.inr (by simpa using hlast))
        unfold zPolyIsNormal at hcs ⊢
        rw [zPolyNormalise, ← hcs]

theorem zPolyIsNormal_iff (p : FmpzPoly) :
    zPolyIsNormal p ↔ p = [] ∨ p.getD (p.length - 1) 0 ≠ 0 :=
  ⟨fun h => if hne : p = [] then Or.inl hne else Or.inr (zPolyIsNormal_last_ne_zero h hne),
   zPolyIsNormal_of_last_ne_zero⟩

theorem zPolyNormalise_eq_take {p : FmpzPoly} {k : Nat} (hk : k ≤ p.length)
    (hzeros : ∀ i, k ≤ i → i < p.length → p.getD i 0 = 0)
    (hlast : k = 0 ∨ p.getD (k - 1) 0 ≠ 0) :
    zPolyNormalise p = p.take k := by
  have hnorm : zPolyIsNormal (p.take k) := by
    rw [zPolyIsNormal_iff]
    rcases hlast with rfl | hne
    · left; simp
    · right
      have hlen : (p.take k).length = k := List.length_take_of_le hk
      rw [hlen]
      have hkpos : 0 < k := by
        cases k with
        | zero =>
          have h0 : p.getD 0 0 = 0 := hzeros 0 (Nat.zero_le _) (by
            cases p with
            | nil => simp at hne
            | cons _ _ => simp)
          exact absurd h0 hne
        | succ _ => omega
      rw [list_getD_lt (by rw [hlen]; omega), List.getElem_take]
      rwa [list_getD_lt (by omega)] at hne
  have hget : ∀ i, (zPolyNormalise p).getD i 0 = (p.take k).getD i 0 := by
    intro i; rw [zPolyNormalise_getD]
    by_cases hi : i < k
    · rw [list_getD_lt (by omega), list_getD_lt (by rw [List.length_take_of_le hk]; omega),
        List.getElem_take]
    · have htk : (p.take k).getD i 0 = 0 :=
        list_getD_eq_zero_of_le (by rw [List.length_take_of_le hk]; omega)
      rw [htk]
      by_cases hip : i < p.length
      · exact hzeros i (by omega) hip
      · exact list_getD_eq_zero_of_le (by omega)
  suffices ∀ a b : FmpzPoly, zPolyIsNormal a → zPolyIsNormal b →
      (∀ i, a.getD i 0 = b.getD i 0) → a = b from
    this _ _ (zPolyIsNormal_normalise p) hnorm hget
  intro a b ha hb hall
  have hlen : a.length = b.length := Classical.byContradiction fun hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hbn : b ≠ [] := fun h0 => by rw [h0] at hlt; simp at hlt
      have hbl := zPolyIsNormal_last_ne_zero hb hbn
      have hal : a.getD (b.length - 1) 0 = 0 := list_getD_eq_zero_of_le (by omega)
      exact hbl (by rw [← hall, hal])
    · have han : a ≠ [] := fun h0 => by rw [h0] at hgt; simp at hgt
      have hal := zPolyIsNormal_last_ne_zero ha han
      have hbl : b.getD (a.length - 1) 0 = 0 := list_getD_eq_zero_of_le (by omega)
      exact hal (by rw [hall, hbl])
  apply List.ext_getElem hlen; intro i h1 h2
  have := hall i
  rwa [list_getD_lt h1, list_getD_lt h2] at this

theorem zPolyNormalise_eq_of_getD {a b : FmpzPoly} (h : ∀ i, a.getD i 0 = b.getD i 0) :
    zPolyNormalise a = zPolyNormalise b := by
  have ha := zPolyIsNormal_normalise a
  have hb := zPolyIsNormal_normalise b
  have hget : ∀ i, (zPolyNormalise a).getD i 0 = (zPolyNormalise b).getD i 0 := fun i => by
    rw [zPolyNormalise_getD, zPolyNormalise_getD, h]
  have hlen : (zPolyNormalise a).length = (zPolyNormalise b).length :=
    Classical.byContradiction fun hne => by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hbn : zPolyNormalise b ≠ [] := fun h0 => by rw [h0] at hlt; simp at hlt
        have hbl := zPolyIsNormal_last_ne_zero hb hbn
        have hal : (zPolyNormalise a).getD ((zPolyNormalise b).length - 1) 0 = 0 :=
          list_getD_eq_zero_of_le (by omega)
        exact hbl (by rw [← hget, hal])
      · have han : zPolyNormalise a ≠ [] := fun h0 => by rw [h0] at hgt; simp at hgt
        have hal := zPolyIsNormal_last_ne_zero ha han
        have hbl : (zPolyNormalise b).getD ((zPolyNormalise a).length - 1) 0 = 0 :=
          list_getD_eq_zero_of_le (by omega)
        exact hal (by rw [hget, hbl])
  apply List.ext_getElem hlen; intro i h1 h2
  have := hget i
  rwa [list_getD_lt h1, list_getD_lt h2] at this

theorem zPolyLead_eq_getD {p : FmpzPoly} (hn : zPolyIsNormal p) (hne : p ≠ []) :
    zPolyLead p = p.getD (p.length - 1) 0 := by
  unfold zPolyLead; rw [← hn]; exact polyLastD_eq_getD p 0 hne

theorem zPolyLead_ne_zero {p : FmpzPoly} (hne : zPolyNormalise p ≠ []) :
    zPolyLead p ≠ 0 := by
  unfold zPolyLead
  rw [polyLastD_eq_getD _ 0 hne]
  exact zPolyIsNormal_last_ne_zero (zPolyIsNormal_normalise p) hne

theorem zPolyLead_normalise (p : FmpzPoly) : zPolyLead (zPolyNormalise p) = zPolyLead p := by
  unfold zPolyLead; rw [zPolyNormalise_idemp]

theorem zPolyToQ_normalise (p : FmpzPoly) :
    qPolyNormalise (zPolyToQ p) = zPolyToQ (zPolyNormalise p) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [zPolyToQ, List.map_cons, qPolyNormalise, zPolyNormalise] at ih ⊢
    rw [ih]
    cases hq : zPolyNormalise cs with
    | nil =>
      simp only [List.map_nil]
      by_cases hc : c = 0
      · subst hc; simp
      · have hcr : (c : Rat) ≠ 0 := by intro h; exact hc (Rat.intCast_inj.mp h)
        simp [hc, hcr]
    | cons d ds => simp

theorem zPolyToQ_inj {a b : FmpzPoly} (h : zPolyToQ a = zPolyToQ b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [zPolyToQ] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp [zPolyToQ] at h
    | cons y ys =>
      simp only [zPolyToQ, List.map_cons, List.cons.injEq] at h
      rw [Rat.intCast_inj.mp h.1, ih h.2]

theorem evalZPolyComplex_eq_evalQPolyComplex (p : FmpzPoly) (z : CComplex) :
    evalZPolyComplex p z = evalQPolyComplex (zPolyToQ p) z := by
  unfold evalZPolyComplex evalQPolyComplex zPolyToQ
  rw [List.map_map]; rfl

theorem zPolyNormalise_eq_of_eval_complex {a b : FmpzPoly}
    (h : ∀ z : CComplex, evalZPolyComplex a z = evalZPolyComplex b z) :
    zPolyNormalise a = zPolyNormalise b := by
  have hq : qPolyNormalise (zPolyToQ a) = qPolyNormalise (zPolyToQ b) := by
    apply qPoly_normalise_eq_of_eval_complex
    intro z; rw [← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyComplex_eq_evalQPolyComplex]
    exact h z
  rw [zPolyToQ_normalise, zPolyToQ_normalise] at hq
  exact zPolyToQ_inj hq

theorem evalZPolyComplex_add (a b : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (zPolyAdd a b) z = evalZPolyComplex a z + evalZPolyComplex b z := by
  unfold zPolyAdd; rw [evalZPolyComplex_normalise, evalZPolyComplex_addRaw]

theorem evalZPolyComplex_scale (c : Int) (p : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (zPolyScale c p) z = CComplex.ofRat (c : Rat) * evalZPolyComplex p z := by
  unfold zPolyScale; rw [evalZPolyComplex_normalise, evalZPolyComplex_map_scale]

theorem evalZPolyComplex_neg (p : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (zPolyNeg p) z = -evalZPolyComplex p z := by
  unfold zPolyNeg; rw [evalZPolyComplex_normalise]
  induction p with
  | nil => change (0 : CComplex) = -0; grind
  | cons c cs ih =>
    simp only [List.map_cons]
    change CComplex.ofRat ((-c : Int) : Rat) + z * evalZPolyComplex (cs.map (- ·)) z =
      -(CComplex.ofRat (c : Rat) + z * evalZPolyComplex cs z)
    rw [ih, Rat.intCast_neg, CComplex.ofRat_neg]; grind

theorem evalZPolyComplex_sub (a b : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (zPolySub a b) z = evalZPolyComplex a z - evalZPolyComplex b z := by
  unfold zPolySub; rw [evalZPolyComplex_add, evalZPolyComplex_neg]; grind

theorem evalZPolyComplex_one (z : CComplex) : evalZPolyComplex zPolyOne z = 1 := by
  change (1 : CComplex) + z * 0 = 1; grind

theorem evalZPolyComplex_zero (z : CComplex) : evalZPolyComplex zPolyZero z = 0 := rfl

theorem evalZPolyComplex_shift (n : Nat) (p : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (zPolyShift n p) z = z ^ n * evalZPolyComplex p z := by
  induction n with
  | zero => change evalZPolyComplex p z = 1 * evalZPolyComplex p z; grind
  | succ k ih =>
    simp only [zPolyShift, List.replicate_succ, List.cons_append] at ih ⊢
    change (0 : CComplex) + z * evalZPolyComplex (List.replicate k 0 ++ p) z =
      (z * z ^ k) * evalZPolyComplex p z
    rw [ih]; grind

theorem zPolyAdd_comm (a b : FmpzPoly) : zPolyAdd a b = zPolyAdd b a := by
  unfold zPolyAdd
  exact zPolyNormalise_eq_of_eval_complex fun z => by
    rw [evalZPolyComplex_addRaw, evalZPolyComplex_addRaw]; grind

theorem zPolyAdd_assoc (a b c : FmpzPoly) :
    zPolyAdd (zPolyAdd a b) c = zPolyAdd a (zPolyAdd b c) := by
  unfold zPolyAdd
  exact zPolyNormalise_eq_of_eval_complex fun z => by
    simp only [evalZPolyComplex_addRaw, evalZPolyComplex_normalise]; grind

theorem zPolyAdd_zero (a : FmpzPoly) : zPolyAdd a [] = zPolyNormalise a := by
  unfold zPolyAdd; exact zPolyNormalise_eq_of_eval_complex fun z => by
    rw [evalZPolyComplex_addRaw]; change evalZPolyComplex a z + 0 = _; grind

theorem zPolyZero_add (a : FmpzPoly) : zPolyAdd [] a = zPolyNormalise a := by
  rw [zPolyAdd_comm, zPolyAdd_zero]

theorem zPolyAdd_neg_cancel (a : FmpzPoly) : zPolyAdd a (zPolyNeg a) = [] := by
  unfold zPolyAdd
  exact (zPolyNormalise_eq_of_eval_complex (b := []) fun z => by
    rw [evalZPolyComplex_addRaw, evalZPolyComplex_neg]; change _ + _ = 0; grind)

theorem zPolySub_self (a : FmpzPoly) : zPolySub a a = [] :=
  zPolyAdd_neg_cancel a

theorem zPolyMul_comm (a b : FmpzPoly) : zPolyMul a b = zPolyMul b a := by
  unfold zPolyMul
  exact zPolyNormalise_eq_of_eval_complex fun z => by
    rw [evalZPolyComplex_mulRaw, evalZPolyComplex_mulRaw]; grind

theorem zPolyMul_assoc (a b c : FmpzPoly) :
    zPolyMul (zPolyMul a b) c = zPolyMul a (zPolyMul b c) := by
  unfold zPolyMul
  exact zPolyNormalise_eq_of_eval_complex fun z => by
    simp only [evalZPolyComplex_mulRaw, evalZPolyComplex_normalise]; grind

theorem zPolyMul_one (a : FmpzPoly) : zPolyMul a zPolyOne = zPolyNormalise a := by
  unfold zPolyMul
  exact zPolyNormalise_eq_of_eval_complex fun z => by
    rw [evalZPolyComplex_mulRaw, evalZPolyComplex_one]; grind

theorem zPolyOne_mul (a : FmpzPoly) : zPolyMul zPolyOne a = zPolyNormalise a := by
  rw [zPolyMul_comm, zPolyMul_one]

theorem zPolyMul_zero (a : FmpzPoly) : zPolyMul a [] = [] := by
  unfold zPolyMul
  exact zPolyNormalise_eq_of_eval_complex (b := []) fun z => by
    rw [evalZPolyComplex_mulRaw]; change _ * 0 = 0; grind

theorem zPolyZero_mul (a : FmpzPoly) : zPolyMul [] a = [] := by
  rw [zPolyMul_comm, zPolyMul_zero]

theorem zPolyMul_add (a b c : FmpzPoly) :
    zPolyMul a (zPolyAdd b c) = zPolyAdd (zPolyMul a b) (zPolyMul a c) := by
  unfold zPolyMul zPolyAdd
  exact zPolyNormalise_eq_of_eval_complex fun z => by
    simp only [evalZPolyComplex_mulRaw, evalZPolyComplex_addRaw, evalZPolyComplex_normalise]; grind

theorem zPolyAdd_mul (a b c : FmpzPoly) :
    zPolyMul (zPolyAdd a b) c = zPolyAdd (zPolyMul a c) (zPolyMul b c) := by
  rw [zPolyMul_comm, zPolyMul_add, zPolyMul_comm c a, zPolyMul_comm c b]

theorem zPolyMul_normalise_left (a b : FmpzPoly) : zPolyMul (zPolyNormalise a) b = zPolyMul a b :=
  zPolyNormalise_eq_of_eval_complex fun z => by
    simp only [evalZPolyComplex_mulRaw, evalZPolyComplex_normalise]

theorem zPolyMul_normalise_right (a b : FmpzPoly) : zPolyMul a (zPolyNormalise b) = zPolyMul a b :=
  by rw [zPolyMul_comm, zPolyMul_normalise_left, zPolyMul_comm]

theorem zPolyScale_eq_mul_const (c : Int) (p : FmpzPoly) :
    zPolyScale c p = zPolyMul [c] p := by
  unfold zPolyScale zPolyMul
  exact zPolyNormalise_eq_of_eval_complex fun z => by
    rw [evalZPolyComplex_map_scale, evalZPolyComplex_mulRaw]
    change _ = (CComplex.ofRat (c : Rat) + z * 0) * _; grind

theorem zPolyScale_one (p : FmpzPoly) : zPolyScale 1 p = zPolyNormalise p := by
  rw [zPolyScale_eq_mul_const]; exact zPolyOne_mul p

theorem zPolyScale_zero (p : FmpzPoly) : zPolyScale 0 p = [] := by
  unfold zPolyScale
  exact zPolyNormalise_eq_of_eval_complex (b := []) fun z => by
    rw [evalZPolyComplex_map_scale]; change (0 : CComplex) * _ = 0; grind

theorem zPolyScale_scale (c d : Int) (p : FmpzPoly) :
    zPolyScale c (zPolyScale d p) = zPolyScale (c * d) p := by
  unfold zPolyScale
  exact zPolyNormalise_eq_of_eval_complex fun z => by
    rw [evalZPolyComplex_map_scale, evalZPolyComplex_normalise, evalZPolyComplex_map_scale,
      evalZPolyComplex_map_scale, Rat.intCast_mul, CComplex.ofRat_mul_grind]; grind

theorem zPolyScale_add (c : Int) (a b : FmpzPoly) :
    zPolyScale c (zPolyAdd a b) = zPolyAdd (zPolyScale c a) (zPolyScale c b) := by
  rw [zPolyScale_eq_mul_const, zPolyScale_eq_mul_const, zPolyScale_eq_mul_const, zPolyMul_add]

theorem zPolyScale_mul_left (c : Int) (a b : FmpzPoly) :
    zPolyScale c (zPolyMul a b) = zPolyMul (zPolyScale c a) b := by
  rw [zPolyScale_eq_mul_const, zPolyScale_eq_mul_const, zPolyMul_assoc]

theorem zPolyScale_mul_right (c : Int) (a b : FmpzPoly) :
    zPolyScale c (zPolyMul a b) = zPolyMul a (zPolyScale c b) := by
  rw [zPolyMul_comm, zPolyScale_mul_left, zPolyMul_comm]

theorem zPolyAddRaw_getD (a b : FmpzPoly) (k : Nat) :
    (zPolyAddRaw a b).getD k 0 = a.getD k 0 + b.getD k 0 := by
  induction a generalizing b k with
  | nil => simp [zPolyAddRaw]
  | cons x xs ih =>
    cases b with
    | nil => simp [zPolyAddRaw]
    | cons y ys =>
      cases k with
      | zero => simp [zPolyAddRaw]
      | succ j => simpa [zPolyAddRaw] using ih ys j

theorem zPolyAdd_getD (a b : FmpzPoly) (k : Nat) :
    (zPolyAdd a b).getD k 0 = a.getD k 0 + b.getD k 0 := by
  unfold zPolyAdd; rw [zPolyNormalise_getD, zPolyAddRaw_getD]

theorem zPolyNeg_getD (p : FmpzPoly) (k : Nat) :
    (zPolyNeg p).getD k 0 = -(p.getD k 0) := by
  unfold zPolyNeg; rw [zPolyNormalise_getD]
  induction p generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ j => simpa using ih j

theorem zPolySub_getD (a b : FmpzPoly) (k : Nat) :
    (zPolySub a b).getD k 0 = a.getD k 0 - b.getD k 0 := by
  unfold zPolySub; rw [zPolyAdd_getD, zPolyNeg_getD]; omega

theorem zPolyScale_getD (c : Int) (p : FmpzPoly) (k : Nat) :
    (zPolyScale c p).getD k 0 = c * p.getD k 0 := by
  unfold zPolyScale; rw [zPolyNormalise_getD]
  induction p generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ j => simpa using ih j

theorem zPolyShift_getD (n : Nat) (p : FmpzPoly) (k : Nat) :
    (zPolyShift n p).getD k 0 = if k < n then 0 else p.getD (k - n) 0 := by
  induction n generalizing k with
  | zero => simp [zPolyShift]
  | succ m ih =>
    cases k with
    | zero => simp [zPolyShift, List.replicate_succ]
    | succ j =>
      simp only [zPolyShift, List.replicate_succ, List.cons_append, List.getD_cons_succ]
      simpa [zPolyShift] using ih j

theorem zPolyMulRaw_getD (a b : FmpzPoly) (k : Nat) :
    (zPolyMulRaw a b).getD k 0 = intSum (fun i => a.getD i 0 * b.getD (k - i) 0) (k + 1) := by
  induction a generalizing k with
  | nil =>
    simp only [zPolyMulRaw, List.getD_nil]
    symm; rw [intSum_congr (g := fun _ => 0) (fun i _ => by simp), intSum_zero]
  | cons x xs ih =>
    simp only [zPolyMulRaw, zPolyAddRaw_getD]
    have hmap : ∀ (l : FmpzPoly) (m : Nat), (l.map (x * ·)).getD m 0 = x * l.getD m 0 := by
      intro l; induction l with
      | nil => intro m; simp
      | cons y ys ihy =>
        intro m; cases m with | zero => simp | succ j => simpa using ihy j
    rw [hmap]
    cases k with
    | zero => simp [intSum]
    | succ j =>
      simp only [List.getD_cons_succ, ih j]
      have hshift : ∀ (f : Nat → Int) (n : Nat),
          f 0 + intSum (fun i => f (i + 1)) n = intSum f (n + 1) := by
        intro f n; induction n with
        | zero => simp [intSum]
        | succ t iht =>
          change f 0 + (intSum (fun i => f (i + 1)) t + f (t + 1)) = intSum f (t + 1) + f (t + 1)
          rw [← iht]; omega
      rw [← hshift (fun i => (x :: xs).getD i 0 * b.getD (j + 1 - i) 0) (j + 1)]
      congr 1
      apply intSum_congr; intro i _
      simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]

theorem zPolyMul_getD (a b : FmpzPoly) (k : Nat) :
    (zPolyMul a b).getD k 0 = intSum (fun i => a.getD i 0 * b.getD (k - i) 0) (k + 1) := by
  unfold zPolyMul; rw [zPolyNormalise_getD, zPolyMulRaw_getD]

theorem zPolyMul_lead_length {a b : FmpzPoly} (ha : zPolyIsNormal a) (hb : zPolyIsNormal b)
    (hane : a ≠ []) (hbne : b ≠ []) :
    (zPolyMul a b).length = a.length + b.length - 1 ∧
    zPolyLead (zPolyMul a b) = zPolyLead a * zPolyLead b := by
  have hla : a.getD (a.length - 1) 0 ≠ 0 := zPolyIsNormal_last_ne_zero ha hane
  have hlb : b.getD (b.length - 1) 0 ≠ 0 := zPolyIsNormal_last_ne_zero hb hbne
  have hapos : 1 ≤ a.length := by cases a with | nil => exact absurd rfl hane | cons _ _ => simp
  have hbpos : 1 ≤ b.length := by cases b with | nil => exact absurd rfl hbne | cons _ _ => simp
  let d := a.length + b.length - 2
  have htop : (zPolyMul a b).getD d 0 = a.getD (a.length - 1) 0 * b.getD (b.length - 1) 0 := by
    rw [zPolyMul_getD]
    rw [intSum_single (fun i => a.getD i 0 * b.getD (d - i) 0) (idx := a.length - 1) (by omega)]
    · rw [show d - (a.length - 1) = b.length - 1 by omega]
    · intro i hi hne
      by_cases hilt : i < a.length - 1
      · have hge : b.length ≤ d - i := by omega
        rw [list_getD_eq_zero_of_le hge, Int.mul_zero]
      · have hge : a.length ≤ i := by omega
        rw [list_getD_eq_zero_of_le hge, Int.zero_mul]
  have habove : ∀ k, d < k → (zPolyMul a b).getD k 0 = 0 := by
    intro k hk; rw [zPolyMul_getD]
    rw [intSum_congr (g := fun _ => 0), intSum_zero]
    intro i hi
    by_cases hia : i < a.length
    · have hge : b.length ≤ k - i := by omega
      rw [list_getD_eq_zero_of_le hge, Int.mul_zero]
    · rw [list_getD_eq_zero_of_le (by omega), Int.zero_mul]
  have htop_nz : (zPolyMul a b).getD d 0 ≠ 0 := by
    rw [htop]; exact Int.mul_ne_zero hla hlb
  have hne : zPolyMul a b ≠ [] := by
    intro h0; rw [h0] at htop_nz; simp at htop_nz
  have hge : d + 1 ≤ (zPolyMul a b).length := Classical.byContradiction fun hlt =>
    htop_nz (list_getD_eq_zero_of_le (by omega))
  have hle : (zPolyMul a b).length ≤ d + 1 := Classical.byContradiction fun hgt => by
    have hl := zPolyIsNormal_last_ne_zero (zPolyIsNormal_normalise _) hne
    exact hl (habove ((zPolyMul a b).length - 1) (by omega))
  have hlen : (zPolyMul a b).length = a.length + b.length - 1 := by omega
  refine ⟨hlen, ?_⟩
  rw [zPolyLead_eq_getD (p := zPolyMul a b) (zPolyIsNormal_normalise _) hne,
    zPolyLead_eq_getD ha hane, zPolyLead_eq_getD hb hbne, hlen,
    show a.length + b.length - 1 - 1 = d by omega, htop]

theorem zPolyMul_eq_zero_iff (a b : FmpzPoly) :
    zPolyMul a b = [] ↔ zPolyNormalise a = [] ∨ zPolyNormalise b = [] := by
  constructor
  · intro h
    by_cases ha : zPolyNormalise a = []
    · exact Or.inl ha
    · by_cases hb : zPolyNormalise b = []
      · exact Or.inr hb
      · exfalso
        rw [← zPolyMul_normalise_left, ← zPolyMul_normalise_right] at h
        have hlen := (zPolyMul_lead_length (zPolyIsNormal_normalise a)
          (zPolyIsNormal_normalise b) ha hb).1
        rw [h] at hlen
        have h1 : 1 ≤ (zPolyNormalise a).length := by
          cases hna : zPolyNormalise a with | nil => exact absurd hna ha | cons _ _ => simp
        have h2 : 1 ≤ (zPolyNormalise b).length := by
          cases hnb : zPolyNormalise b with | nil => exact absurd hnb hb | cons _ _ => simp
        simp at hlen; omega
  · rintro (ha | hb)
    · rw [← zPolyMul_normalise_left, ha, zPolyZero_mul]
    · rw [← zPolyMul_normalise_right, hb, zPolyMul_zero]

theorem zPolyMul_cancel_right {a c b : FmpzPoly} (hb : zPolyNormalise b ≠ [])
    (heq : zPolyMul a b = zPolyMul c b) : zPolyNormalise a = zPolyNormalise c := by
  have hsub : zPolyMul (zPolySub a c) b = [] := by
    have h1 := zPolyNormalise_eq_of_eval_complex (a := zPolyMul (zPolySub a c) b) (b := [])
      fun z => by
        rw [evalZPolyComplex_mul, evalZPolyComplex_sub]
        have he := congrArg (fun p => evalZPolyComplex p z) heq
        rw [evalZPolyComplex_mul, evalZPolyComplex_mul] at he
        change (_ - _) * _ = 0; grind
    simpa [zPolyMul, zPolyNormalise_idemp, zPolyNormalise] using h1
  rcases (zPolyMul_eq_zero_iff _ _).mp hsub with h0 | hb0
  · have hsub0 : zPolySub a c = [] := by
      unfold zPolySub zPolyAdd at h0 ⊢; rwa [zPolyNormalise_idemp] at h0
    apply zPolyNormalise_eq_of_getD; intro i
    have hi := congrArg (fun p => p.getD i 0) hsub0
    rw [zPolySub_getD, List.getD_nil] at hi; omega
  · exact absurd hb0 hb

theorem zPolyDerivAux_getD (idx : Nat) (cs : FmpzPoly) (i : Nat) :
    (zPolyDerivAux idx cs).getD i 0 = ((idx + i : Nat) : Int) * cs.getD i 0 := by
  induction cs generalizing idx i with
  | nil => simp [zPolyDerivAux]
  | cons c rest ih =>
    cases i with
    | zero => simp [zPolyDerivAux]
    | succ j =>
      simp only [zPolyDerivAux, List.getD_cons_succ, ih (idx + 1) j]
      congr 2; omega

theorem zPolyDeriv_getD (p : FmpzPoly) (i : Nat) :
    (zPolyDeriv p).getD i 0 = ((i + 1 : Nat) : Int) * p.getD (i + 1) 0 := by
  cases p with
  | nil => simp [zPolyDeriv]
  | cons c cs =>
    simp only [zPolyDeriv, zPolyNormalise_getD, zPolyDerivAux_getD, List.getD_cons_succ]
    congr 2; omega

theorem zPolyInflateAux_getD (gap : Nat) (p : FmpzPoly) (k : Nat) :
    (zPolyInflateAux gap p).getD k 0 =
      if k % (gap + 1) = 0 then p.getD (k / (gap + 1)) 0 else 0 := by
  induction p generalizing k with
  | nil => simp [zPolyInflateAux]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [zPolyInflateAux]
      cases k with
      | zero => simp
      | succ j =>
        by_cases hm : (j + 1) % (gap + 1) = 0
        · have hdiv : 1 ≤ (j + 1) / (gap + 1) :=
            Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos j) (Nat.dvd_of_mod_eq_zero hm))
              (Nat.succ_pos gap)
          simp only [hm, ↓reduceIte]
          rw [list_getD_eq_zero_of_le (l := [c]) (by simp),
            list_getD_eq_zero_of_le (l := [c]) (by simp; omega)]
        · simp [hm]
    | cons d ds =>
      simp only [zPolyInflateAux]
      cases k with
      | zero => simp
      | succ j =>
        simp only [List.getD_cons_succ]
        by_cases hj : j < gap
        · have hne : (j + 1) % (gap + 1) ≠ 0 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp only [hne, ↓reduceIte]
          rw [list_getD_lt (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_replicate]
        · have hge : (List.replicate gap (0 : Int)).length ≤ j := by simp; omega
          have hget : (List.replicate gap (0 : Int) ++ zPolyInflateAux gap (d :: ds)).getD j 0 =
              (zPolyInflateAux gap (d :: ds)).getD (j - gap) 0 := by
            by_cases hlt : j - gap < (zPolyInflateAux gap (d :: ds)).length
            · rw [list_getD_lt (by simp; omega), List.getElem_append_right hge,
                list_getD_lt hlt]; simp
            · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]
          rw [hget, ih (j - gap)]
          have hsub : j + 1 = (j - gap) + (gap + 1) := by omega
          rw [hsub, Nat.add_mod_right, Nat.add_div_right _ (by omega)]
          split <;> simp

theorem zPolyInflate_getD (p : FmpzPoly) {n : Nat} (hn : 1 ≤ n) (k : Nat) :
    (zPolyInflate p n).getD k 0 = if k % n = 0 then p.getD (k / n) 0 else 0 := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      simp only [zPolyInflate, Nat.zero_add, Nat.mod_one, Nat.div_one, ↓reduceIte]
      exact zPolyNormalise_getD p k
    | succ g =>
      simp only [zPolyInflate, zPolyNormalise_getD, zPolyInflateAux_getD, zPolyNormalise_getD]

theorem evalZPolyComplex_inflateAux (gap : Nat) (p : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (zPolyInflateAux gap p) z = evalZPolyComplex p (z ^ (gap + 1)) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [zPolyInflateAux]
      change CComplex.ofRat (c : Rat) + z * 0 = CComplex.ofRat (c : Rat) + z ^ (gap + 1) * 0
      grind
    | cons d ds =>
      simp only [zPolyInflateAux]
      have hsh : evalZPolyComplex (List.replicate gap 0 ++ zPolyInflateAux gap (d :: ds)) z =
          z ^ gap * evalZPolyComplex (zPolyInflateAux gap (d :: ds)) z :=
        evalZPolyComplex_shift gap _ z
      change CComplex.ofRat (c : Rat) + z * evalZPolyComplex _ z =
        CComplex.ofRat (c : Rat) + z ^ (gap + 1) * evalZPolyComplex (d :: ds) (z ^ (gap + 1))
      rw [hsh, ih]; change _ + z * (z ^ gap * _) = _ + (z * z ^ gap) * _; grind

theorem evalZPolyComplex_inflate (p : FmpzPoly) {n : Nat} (hn : 1 ≤ n) (z : CComplex) :
    evalZPolyComplex (zPolyInflate p n) z = evalZPolyComplex p (z ^ n) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      simp only [zPolyInflate, evalZPolyComplex_normalise]
      have h1 : z ^ 1 = z := by change z * 1 = z; grind
      rw [h1]
    | succ g =>
      simp only [zPolyInflate, evalZPolyComplex_normalise, evalZPolyComplex_inflateAux]

theorem zPolyInflate_mul (a b : FmpzPoly) {n : Nat} (hn : 1 ≤ n) :
    zPolyInflate (zPolyMul a b) n = zPolyMul (zPolyInflate a n) (zPolyInflate b n) := by
  have h1 : zPolyNormalise (zPolyInflate (zPolyMul a b) n) =
      zPolyNormalise (zPolyMul (zPolyInflate a n) (zPolyInflate b n)) :=
    zPolyNormalise_eq_of_eval_complex fun z => by
      rw [evalZPolyComplex_inflate _ hn, evalZPolyComplex_mul, evalZPolyComplex_mul,
        evalZPolyComplex_inflate _ hn, evalZPolyComplex_inflate _ hn]
  have hnorm : zPolyIsNormal (zPolyInflate (zPolyMul a b) n) := by
    cases n with
    | zero => omega
    | succ m => cases m with
      | zero => exact zPolyIsNormal_normalise _
      | succ g => exact zPolyIsNormal_normalise _
  rw [← hnorm] at h1
  simpa [zPolyMul, zPolyNormalise_idemp] using h1

theorem zPolyInflate_xnMinusOne {k n : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    zPolyInflate (zPolyXnMinusOne k) n = zPolyXnMinusOne (k * n) := by
  have hkn : 1 ≤ k * n := Nat.mul_pos hk hn
  have hnorm1 : zPolyIsNormal (zPolyInflate (zPolyXnMinusOne k) n) := by
    cases n with
    | zero => omega
    | succ m => cases m with
      | zero => exact zPolyIsNormal_normalise _
      | succ g => exact zPolyIsNormal_normalise _
  have hnorm2 : zPolyIsNormal (zPolyXnMinusOne (k * n)) := by
    cases h : k * n with
    | zero => omega
    | succ t =>
      apply zPolyIsNormal_of_last_ne_zero; right
      simp only [zPolyXnMinusOne, List.length_cons, List.length_append, List.length_replicate]
      rw [list_getD_lt (by simp)]
      simp [List.getElem_append_right]
  have heq : zPolyNormalise (zPolyInflate (zPolyXnMinusOne k) n) =
      zPolyNormalise (zPolyXnMinusOne (k * n)) := by
    apply zPolyNormalise_eq_of_eval_complex; intro z
    rw [evalZPolyComplex_inflate _ hn, evalZPolyComplex_xnMinusOne hk,
      evalZPolyComplex_xnMinusOne hkn]
    have hpow : ∀ a b : Nat, (z ^ b) ^ a = z ^ (a * b) := by
      intro a b; induction a with
      | zero => simp; rfl
      | succ t iht =>
        rw [show (t + 1) * b = b + t * b by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]]
        have hadd : ∀ u v : Nat, z ^ (u + v) = z ^ u * z ^ v := by
          intro u v; induction u with
          | zero => rw [Nat.zero_add]; change z ^ v = 1 * z ^ v; grind
          | succ s ihs =>
            rw [Nat.succ_add]; change z * z ^ (s + v) = (z * z ^ s) * z ^ v; rw [ihs]; grind
        rw [hadd]; change z ^ b * (z ^ b) ^ t = _; rw [iht]
    rw [hpow k n]
  rw [← hnorm1, ← hnorm2] at heq; exact heq

theorem evalZPoly_drop_step {p : FmpzPoly} {x : Rat} {i : Nat} (hi : i < p.length) :
    evalZPoly (p.drop i) x = (p[i]'hi : Rat) + x * evalZPoly (p.drop (i + 1)) x := by
  rw [List.drop_eq_getElem_cons hi, evalZPoly]

/-! ## 2. Content, Primitive Part, Gauss's Lemma, & PRS GCD -/

private theorem foldl_gcd_eq (g : Nat) (p : FmpzPoly) :
    p.foldl (fun acc c => Nat.gcd acc c.natAbs) g = Nat.gcd g (zPolyContent p) := by
  induction p generalizing g with
  | nil => simp [zPolyContent]
  | cons c cs ih =>
    simp only [List.foldl_cons, zPolyContent, Nat.gcd_zero_left]
    rw [ih (Nat.gcd g c.natAbs), ih c.natAbs, Nat.gcd_assoc]

theorem zPolyContent_cons (c : Int) (cs : FmpzPoly) :
    zPolyContent (c :: cs) = Nat.gcd c.natAbs (zPolyContent cs) := by
  simp only [zPolyContent, List.foldl_cons, Nat.gcd_zero_left]
  exact foldl_gcd_eq c.natAbs cs

theorem zPolyContent_dvd_iff (p : FmpzPoly) (g : Nat) :
    g ∣ zPolyContent p ↔ ∀ c ∈ p, g ∣ c.natAbs := by
  induction p with
  | nil => simp [zPolyContent]
  | cons c cs ih =>
    rw [zPolyContent_cons, Nat.dvd_gcd_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

theorem zPolyContent_dvd_getD (p : FmpzPoly) (i : Nat) :
    (zPolyContent p : Int) ∣ p.getD i 0 := by
  by_cases hi : i < p.length
  · rw [list_getD_lt hi]
    have h := (zPolyContent_dvd_iff p (zPolyContent p)).mp (Nat.dvd_refl _) (p[i]'hi)
      (List.getElem_mem hi)
    exact Int.ofNat_dvd_left.mpr h
  · rw [list_getD_eq_zero_of_le (by omega)]; exact Int.dvd_zero _

theorem zPolyContent_normalise (p : FmpzPoly) :
    zPolyContent (zPolyNormalise p) = zPolyContent p := by
  apply Nat.dvd_antisymm
  · rw [zPolyContent_dvd_iff]; intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have h1 := zPolyContent_dvd_getD (zPolyNormalise p) i
    rw [zPolyNormalise_getD, list_getD_lt hi] at h1
    exact Int.ofNat_dvd_left.mp h1
  · rw [zPolyContent_dvd_iff]; intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have h1 := zPolyContent_dvd_getD p i
    rw [← zPolyNormalise_getD, list_getD_lt hi] at h1
    exact Int.ofNat_dvd_left.mp h1

theorem zPolyContent_eq_zero_iff (p : FmpzPoly) :
    zPolyContent p = 0 ↔ zPolyNormalise p = [] := by
  rw [← zPolyContent_normalise]
  constructor
  · intro h
    cases hq : zPolyNormalise p with
    | nil => rfl
    | cons c cs =>
      have hl := zPolyIsNormal_last_ne_zero (zPolyIsNormal_normalise p) (by rw [hq]; simp)
      have hd := zPolyContent_dvd_getD (zPolyNormalise p) ((zPolyNormalise p).length - 1)
      rw [h] at hd; exact absurd (Int.zero_dvd.mp hd) hl
  · intro h; rw [h]; rfl

theorem zPolyContent_pos {p : FmpzPoly} (hne : zPolyNormalise p ≠ []) : 0 < zPolyContent p :=
  Nat.pos_of_ne_zero fun h0 => hne ((zPolyContent_eq_zero_iff p).mp h0)

theorem zPolyContent_scale (c : Int) (p : FmpzPoly) :
    zPolyContent (zPolyScale c p) = c.natAbs * zPolyContent p := by
  unfold zPolyScale; rw [zPolyContent_normalise]
  induction p with
  | nil => simp [zPolyContent]
  | cons a as ih =>
    rw [List.map_cons, zPolyContent_cons, zPolyContent_cons, ih, Int.natAbs_mul,
      Nat.gcd_mul_left]

theorem zPolyScale_content_primitivePart (p : FmpzPoly) :
    let d : Int := if zPolyLead p < 0 then -(zPolyContent p : Int) else (zPolyContent p : Int)
    zPolyScale d (zPolyPrimitivePart p) = zPolyNormalise p := by
  intro d
  unfold zPolyPrimitivePart
  cases hq : zPolyNormalise p with
  | nil =>
    simp only [zPolyScale, List.map_nil, zPolyNormalise]
  | cons x xs =>
    have hne : zPolyNormalise p ≠ [] := by rw [hq]; simp
    have hcpos : 0 < zPolyContent p := zPolyContent_pos hne
    have hcp : zPolyContent (x :: xs) = zPolyContent p := by rw [← hq, zPolyContent_normalise]
    have hlp : zPolyLead (x :: xs) = zPolyLead p := by rw [← hq, zPolyLead_normalise]
    have hdne : d ≠ 0 := by dsimp only [d]; split <;> omega
    have hdeq : (if zPolyLead (x :: xs) < 0 then -(zPolyContent (x :: xs) : Int)
        else (zPolyContent (x :: xs) : Int)) = d := by rw [hlp, hcp]
    simp only [hdeq, hdne, ↓reduceIte]
    have hnormX : x :: xs = zPolyNormalise (x :: xs) := by
      rw [← hq, zPolyNormalise_idemp]
    suffices h : zPolyScale d (zPolyNormalise ((x :: xs).map fun v => v.tdiv d)) =
        zPolyNormalise (x :: xs) by rwa [← hnormX] at h
    unfold zPolyScale
    apply zPolyNormalise_eq_of_getD; intro i
    have hsc := zPolyScale_getD d (zPolyNormalise ((x :: xs).map fun v => v.tdiv d)) i
    unfold zPolyScale at hsc; rw [zPolyNormalise_getD] at hsc
    rw [hsc, zPolyNormalise_getD]
    by_cases hi : i < (x :: xs).length
    · have hget : ((x :: xs).map fun v => v.tdiv d).getD i 0 = ((x :: xs)[i]'hi).tdiv d := by
        rw [list_getD_lt (by rw [List.length_map]; exact hi), List.getElem_map]
      rw [hget, list_getD_lt hi]
      have hdvd_c : (zPolyContent p : Int) ∣ (x :: xs)[i]'hi := by
        have := zPolyContent_dvd_getD (x :: xs) i
        rwa [hcp, list_getD_lt hi] at this
      have hdvd : d ∣ (x :: xs)[i]'hi := by
        dsimp only [d]; split
        · exact Int.neg_dvd.mpr hdvd_c
        · exact hdvd_c
      exact Int.mul_tdiv_cancel' hdvd
    · rw [list_getD_eq_zero_of_le (l := (x :: xs).map fun v => v.tdiv d)
          (by rw [List.length_map]; omega),
        list_getD_eq_zero_of_le (by omega), Int.mul_zero]

theorem zPolyPrimitivePart_normal (p : FmpzPoly) : zPolyIsNormal (zPolyPrimitivePart p) := by
  unfold zPolyPrimitivePart
  cases zPolyNormalise p with
  | nil => rfl
  | cons c cs =>
    dsimp only
    by_cases h0 : (if zPolyLead (c :: cs) < 0 then -(zPolyContent (c :: cs) : Int)
        else (zPolyContent (c :: cs) : Int)) = 0
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [h0, ↓reduceIte]; exact zPolyIsNormal_normalise _

theorem zPolyPrimitivePart_props {p : FmpzPoly} (hne : zPolyNormalise p ≠ []) :
    zPolyIsPrimitive (zPolyPrimitivePart p) ∧
    (zPolyPrimitivePart p).length = (zPolyNormalise p).length := by
  have hsc := zPolyScale_content_primitivePart p
  dsimp only at hsc
  let d : Int := if zPolyLead p < 0 then -(zPolyContent p : Int) else (zPolyContent p : Int)
  change zPolyScale d (zPolyPrimitivePart p) = zPolyNormalise p at hsc
  have hcpos : 0 < zPolyContent p := zPolyContent_pos hne
  have hdabs : d.natAbs = zPolyContent p := by dsimp only [d]; split <;> simp
  have hdne : d ≠ 0 := by omega
  have hprne : zPolyPrimitivePart p ≠ [] := by
    intro h0; rw [h0, zPolyScale] at hsc; simp [zPolyNormalise] at hsc; exact hne hsc
  have hnorm := zPolyPrimitivePart_normal p
  have hcnt : zPolyContent (zPolyPrimitivePart p) = 1 := by
    have h1 := congrArg zPolyContent hsc
    rw [zPolyContent_scale, zPolyContent_normalise, hdabs] at h1
    exact Nat.eq_of_mul_eq_mul_left hcpos (by omega)
  have hdl : zPolyScale d (zPolyPrimitivePart p) = zPolyMul [d] (zPolyPrimitivePart p) :=
    zPolyScale_eq_mul_const d _
  have hdnorm : zPolyIsNormal [d] := zPolyIsNormal_of_last_ne_zero (Or.inr (by simpa using hdne))
  have hml := zPolyMul_lead_length hdnorm hnorm (by simp) hprne
  rw [← hdl, hsc] at hml
  have hlead_d : zPolyLead [d] = d := by rw [zPolyLead_eq_getD hdnorm (by simp)]; rfl
  rw [hlead_d, zPolyLead_normalise] at hml
  have hlead_pos : 0 < zPolyLead (zPolyPrimitivePart p) := by
    have hlne : zPolyLead p ≠ 0 := zPolyLead_ne_zero hne
    have hm := hml.2
    dsimp only [d] at hm
    by_cases hneg : zPolyLead p < 0
    · simp only [hneg, ↓reduceIte] at hm
      have h1 : 0 < -(zPolyLead p) := by omega
      have h2 : (zPolyContent p : Int) * zPolyLead (zPolyPrimitivePart p) = -(zPolyLead p) := by
        rw [Int.neg_mul] at hm; omega
      exact Classical.byContradiction fun hle => by
        have : (zPolyContent p : Int) * zPolyLead (zPolyPrimitivePart p) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
    · simp only [hneg, ↓reduceIte] at hm
      have h1 : 0 < zPolyLead p := by omega
      exact Classical.byContradiction fun hle => by
        have : (zPolyContent p : Int) * zPolyLead (zPolyPrimitivePart p) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
  refine ⟨⟨hnorm, hprne, hcnt, hlead_pos⟩, ?_⟩
  have := hml.1; simp at this; omega

/-- Elementary prime factor existence without Mathlib: minimal divisor `> 1` is prime-like
(satisfies Euclid's lemma `p ∣ x * y → p ∣ x ∨ p ∣ y`). -/
private theorem exists_euclid_divisor {n : Nat} (hn : 1 < n) :
    ∃ p : Nat, 1 < p ∧ p ∣ n ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b := by
  suffices ∀ m : Nat, 1 < m → ∃ p : Nat, 1 < p ∧ p ∣ m ∧
      (∀ d, 1 < d → d ∣ p → d = p) by
    obtain ⟨p, hp1, hpdvd, hmin⟩ := this n hn
    refine ⟨p, hp1, hpdvd, fun a b hab => ?_⟩
    by_cases hpa : p ∣ a
    · exact Or.inl hpa
    · right
      have hcop : Nat.gcd p a = 1 := by
        have hg := Nat.gcd_dvd_left p a
        by_cases hg1 : Nat.gcd p a = 1
        · exact hg1
        · have hg0 : Nat.gcd p a ≠ 0 := fun h0 => by
            have := Nat.eq_zero_of_gcd_eq_zero_left h0; omega
          have hgp := hmin (Nat.gcd p a) (by omega) hg
          exact absurd (hgp ▸ Nat.gcd_dvd_right p a) hpa
      have h1 := Nat.gcd_mul_right p b a
      rw [hcop, Nat.one_mul] at h1
      rw [← h1]
      exact Nat.dvd_gcd (Nat.dvd_mul_right p b) hab
  intro m
  induction m using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hall : ∀ d, 1 < d → d < k → ¬ (d ∣ k)
    · refine ⟨k, hk, Nat.dvd_refl k, fun d hd1 hdk => ?_⟩
      have hle : d ≤ k := Nat.le_of_dvd (by omega) hdk
      by_cases hlt : d < k
      · exact absurd hdk (hall d hd1 hlt)
      · omega
    · have hex : ∃ d, 1 < d ∧ d < k ∧ d ∣ k := by
        apply Classical.byContradiction; intro hno
        exact hall fun d hd1 hlt hdvd => hno ⟨d, hd1, hlt, hdvd⟩
      obtain ⟨d, hd1, hdk, hdvd⟩ := hex
      obtain ⟨p, hp1, hpd, hmin⟩ := ih d hdk hd1
      exact ⟨p, hp1, Nat.dvd_trans hpd hdvd, hmin⟩

private theorem euclid_divisor_int {p : Nat}
    (hpr : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b) {x y : Int}
    (h : (p : Int) ∣ x * y) : (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have h1 : p ∣ x.natAbs * y.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp h
  rcases hpr x.natAbs y.natAbs h1 with h2 | h2
  · exact Or.inl (Int.ofNat_dvd_left.mpr h2)
  · exact Or.inr (Int.ofNat_dvd_left.mpr h2)

/-- **Gauss's Lemma (`zPolyContent_mul`):** `content(a * b) = content(a) * content(b)`. -/
public theorem zPolyContent_mul (a b : FmpzPoly) :
    zPolyContent (zPolyMul a b) = zPolyContent a * zPolyContent b := by
  by_cases ha : zPolyNormalise a = []
  · rw [(zPolyContent_eq_zero_iff a).mpr ha, Nat.zero_mul,
      (zPolyContent_eq_zero_iff _).mpr (by rw [(zPolyMul_eq_zero_iff a b).mpr (Or.inl ha)]; rfl)]
  · by_cases hb : zPolyNormalise b = []
    · rw [(zPolyContent_eq_zero_iff b).mpr hb, Nat.mul_zero,
        (zPolyContent_eq_zero_iff _).mpr (by rw [(zPolyMul_eq_zero_iff a b).mpr (Or.inr hb)]; rfl)]
    · have hpa := (zPolyPrimitivePart_props ha).1
      have hpb := (zPolyPrimitivePart_props hb).1
      have hsa := zPolyScale_content_primitivePart a
      have hsb := zPolyScale_content_primitivePart b
      dsimp only at hsa hsb
      let da : Int := if zPolyLead a < 0 then -(zPolyContent a : Int) else (zPolyContent a : Int)
      let db : Int := if zPolyLead b < 0 then -(zPolyContent b : Int) else (zPolyContent b : Int)
      change zPolyScale da (zPolyPrimitivePart a) = zPolyNormalise a at hsa
      change zPolyScale db (zPolyPrimitivePart b) = zPolyNormalise b at hsb
      have hda : da.natAbs = zPolyContent a := by dsimp only [da]; split <;> simp
      have hdb : db.natAbs = zPolyContent b := by dsimp only [db]; split <;> simp
      have hmul : zPolyMul a b =
          zPolyScale (da * db) (zPolyMul (zPolyPrimitivePart a) (zPolyPrimitivePart b)) := by
        rw [← zPolyMul_normalise_left, ← zPolyMul_normalise_right, ← hsa, ← hsb,
          ← zPolyScale_mul_left, ← zPolyScale_mul_right, zPolyScale_scale]
      rw [hmul, zPolyContent_scale, Int.natAbs_mul, hda, hdb]
      suffices h1 : zPolyContent (zPolyMul (zPolyPrimitivePart a) (zPolyPrimitivePart b)) = 1 by
        rw [h1, Nat.mul_one]
      let u := zPolyPrimitivePart a
      let v := zPolyPrimitivePart b
      have hcu : zPolyContent u = 1 := hpa.2.2.1
      have hcv : zPolyContent v = 1 := hpb.2.2.1
      have huvne : zPolyNormalise (zPolyMul u v) ≠ [] := by
        unfold zPolyMul; rw [zPolyNormalise_idemp]
        intro h0
        rcases (zPolyMul_eq_zero_iff u v).mp h0 with h1 | h1
        · rw [← hpa.1] at h1; exact hpa.2.1 h1
        · rw [← hpb.1] at h1; exact hpb.2.1 h1
      have hcpos : 0 < zPolyContent (zPolyMul u v) := zPolyContent_pos huvne
      exact Classical.byContradiction fun hne1 => by
        change zPolyContent (zPolyMul u v) ≠ 1 at hne1
        obtain ⟨p, hp1, hpdvd, hpr⟩ := exists_euclid_divisor (n := zPolyContent (zPolyMul u v))
          (by omega)
        have hmin_idx : ∀ (w : FmpzPoly), zPolyContent w = 1 →
            ∃ i : Nat, ¬ ((p : Int) ∣ w.getD i 0) ∧ ∀ r < i, (p : Int) ∣ w.getD r 0 := by
          intro w hcw
          have hex : ∃ i, ¬ ((p : Int) ∣ w.getD i 0) := by
            apply Classical.byContradiction; intro hall
            have hdiv : p ∣ zPolyContent w := by
              rw [zPolyContent_dvd_iff]; intro c hc
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
              have h1 : (p : Int) ∣ w.getD i 0 :=
                Classical.byContradiction fun hnd => hall ⟨i, hnd⟩
              rw [list_getD_lt hi] at h1; exact Int.ofNat_dvd_left.mp h1
            rw [hcw] at hdiv; have := Nat.le_of_dvd (by omega) hdiv; omega
          obtain ⟨k, hk⟩ := hex
          suffices ∀ n : Nat, ¬ ((p : Int) ∣ w.getD n 0) →
              ∃ i ≤ n, ¬ ((p : Int) ∣ w.getD i 0) ∧ ∀ r < i, (p : Int) ∣ w.getD r 0 by
            obtain ⟨i, _, hi, hprev⟩ := this k hk; exact ⟨i, hi, hprev⟩
          intro n; induction n using Nat.strongRecOn with
          | ind m ihm =>
            intro hnm
            by_cases hall : ∀ r < m, (p : Int) ∣ w.getD r 0
            · exact ⟨m, Nat.le_refl m, hnm, hall⟩
            · have hex' : ∃ r < m, ¬ ((p : Int) ∣ w.getD r 0) := by
                apply Classical.byContradiction; intro hno
                exact hall fun r hrm => Classical.byContradiction fun hnd => hno ⟨r, hrm, hnd⟩
              obtain ⟨r, hrm, hnr⟩ := hex'
              obtain ⟨i, hir, hi, hprev⟩ := ihm r hrm hnr
              exact ⟨i, by omega, hi, hprev⟩
        obtain ⟨i, hpi, hiprev⟩ := hmin_idx u hcu
        obtain ⟨j, hpj, hjprev⟩ := hmin_idx v hcv
        have hdvd_ij : (p : Int) ∣ (zPolyMul u v).getD (i + j) 0 :=
          Int.dvd_trans (Int.ofNat_dvd.mpr hpdvd) (zPolyContent_dvd_getD _ (i + j))
        rw [zPolyMul_getD] at hdvd_ij
        have hsplit : intSum (fun r => u.getD r 0 * v.getD (i + j - r) 0) (i + j + 1) =
            u.getD i 0 * v.getD j 0 +
            intSum (fun r => if r = i then 0 else u.getD r 0 * v.getD (i + j - r) 0)
              (i + j + 1) := by
          have hsum := intSum_add (fun r => if r = i then u.getD i 0 * v.getD j 0 else 0)
            (fun r => if r = i then 0 else u.getD r 0 * v.getD (i + j - r) 0) (i + j + 1)
          have hcon : intSum (fun r => u.getD r 0 * v.getD (i + j - r) 0) (i + j + 1) =
              intSum (fun r => (if r = i then u.getD i 0 * v.getD j 0 else 0) +
                (if r = i then 0 else u.getD r 0 * v.getD (i + j - r) 0)) (i + j + 1) := by
            apply intSum_congr; intro r _
            by_cases hri : r = i
            · subst hri; simp
            · simp [hri]
          rw [hcon, hsum]
          congr 1
          rw [intSum_single (fun r => if r = i then u.getD i 0 * v.getD j 0 else 0)
            (idx := i) (by omega) (fun r _ hne => by simp [hne])]
          simp
        have hrest_dvd : (p : Int) ∣
            intSum (fun r => if r = i then 0 else u.getD r 0 * v.getD (i + j - r) 0)
              (i + j + 1) := by
          apply intSum_dvd; intro r hr
          by_cases hri : r = i
          · simp [hri]
          · simp only [hri, ↓reduceIte]
            by_cases hlt : r < i
            · exact Int.dvd_mul_of_dvd_left (hiprev r hlt)
            · exact Int.dvd_mul_of_dvd_right (hjprev (i + j - r) (by omega))
        rw [hsplit] at hdvd_ij
        have hprod_dvd : (p : Int) ∣ u.getD i 0 * v.getD j 0 := by
          have := Int.dvd_sub hdvd_ij hrest_dvd; simpa using this
        rcases euclid_divisor_int hpr hprod_dvd with h1 | h2
        · exact hpi h1
        · exact hpj h2

theorem zPolyDivides_of_scale_divides {c : Int} {d a : FmpzPoly}
    (hc : c ≠ 0) (hd : zPolyIsPrimitive d) (hdiv : zPolyDivides d (zPolyScale c a)) :
    zPolyDivides d a := by
  obtain ⟨q, hq⟩ := hdiv
  unfold zPolyScale at hq; rw [zPolyNormalise_idemp] at hq
  change zPolyScale c a = zPolyMul q d at hq
  have hcnt := congrArg zPolyContent hq
  rw [zPolyContent_scale, zPolyContent_mul, hd.2.2.1, Nat.mul_one] at hcnt
  have hcdvd : c.natAbs ∣ zPolyContent q := ⟨zPolyContent a, hcnt.symm⟩
  let q' : FmpzPoly := q.map fun x => x.tdiv c
  refine ⟨q', ?_⟩
  have hqeq : zPolyScale c q' = zPolyNormalise q := by
    unfold zPolyScale
    apply zPolyNormalise_eq_of_getD; intro i
    have hsc := zPolyScale_getD c q' i
    unfold zPolyScale at hsc; rw [zPolyNormalise_getD] at hsc
    rw [hsc]
    by_cases hi : i < q.length
    · rw [list_getD_lt (by simp [q', hi]), List.getElem_map, list_getD_lt hi]
      have h1 : (zPolyContent q : Int) ∣ q[i]'hi := by
        have := zPolyContent_dvd_getD q i; rwa [list_getD_lt hi] at this
      have h2 : c ∣ (zPolyContent q : Int) := by
        have := Int.ofNat_dvd.mpr hcdvd
        exact Int.dvd_trans (Int.dvd_natAbs.mpr (Int.dvd_refl _)) this
      exact Int.mul_tdiv_cancel' (Int.dvd_trans h2 h1)
    · rw [list_getD_eq_zero_of_le (by simp [q']; omega), list_getD_eq_zero_of_le (by omega),
        Int.mul_zero]
  have hmul : zPolyScale c (zPolyMul q' d) = zPolyScale c a := by
    rw [zPolyScale_mul_left, hqeq, zPolyMul_normalise_left, ← hq]
  unfold zPolyMul
  apply zPolyNormalise_eq_of_getD; intro i
  have hi := congrArg (fun p => p.getD i 0) hmul
  rw [zPolyScale_getD, zPolyScale_getD] at hi
  have hmul_eq : (zPolyMul q' d).getD i 0 = a.getD i 0 := (Int.mul_eq_mul_left_iff hc).mp hi
  unfold zPolyMul at hmul_eq; rw [zPolyNormalise_getD] at hmul_eq
  exact hmul_eq.symm

theorem zPolyDivides_primitivePart {d a : FmpzPoly} (hd : zPolyIsPrimitive d)
    (ha : zPolyNormalise a ≠ []) (hdiv : zPolyDivides d a) :
    zPolyDivides d (zPolyPrimitivePart a) := by
  have hsa := zPolyScale_content_primitivePart a
  dsimp only at hsa
  let c : Int := if zPolyLead a < 0 then -(zPolyContent a : Int) else (zPolyContent a : Int)
  change zPolyScale c (zPolyPrimitivePart a) = zPolyNormalise a at hsa
  have hcpos : 0 < zPolyContent a := zPolyContent_pos ha
  have hcne : c ≠ 0 := by dsimp only [c]; split <;> omega
  apply zPolyDivides_of_scale_divides hcne hd
  rw [hsa]
  obtain ⟨q, hq⟩ := hdiv
  exact ⟨q, by rw [zPolyNormalise_idemp]; exact hq⟩

theorem zPolyDivides_of_primitivePart_divides {d a : FmpzPoly}
    (hdiv : zPolyDivides d (zPolyPrimitivePart a)) : zPolyDivides d a := by
  have hsa := zPolyScale_content_primitivePart a
  dsimp only at hsa
  let c : Int := if zPolyLead a < 0 then -(zPolyContent a : Int) else (zPolyContent a : Int)
  change zPolyScale c (zPolyPrimitivePart a) = zPolyNormalise a at hsa
  obtain ⟨q, hq⟩ := hdiv
  rw [← zPolyPrimitivePart_normal a] at hq
  refine ⟨zPolyScale c q, ?_⟩
  rw [← hsa, hq, zPolyScale_mul_left]

theorem zPolyDivides_trans {a b c : FmpzPoly} (h1 : zPolyDivides a b) (h2 : zPolyDivides b c) :
    zPolyDivides a c := by
  obtain ⟨q1, hq1⟩ := h1; obtain ⟨q2, hq2⟩ := h2
  refine ⟨zPolyMul q2 q1, ?_⟩
  rw [hq2, ← zPolyMul_normalise_right, hq1, zPolyMul_assoc]

theorem zPolyDivides_add {d a b : FmpzPoly} (h1 : zPolyDivides d a) (h2 : zPolyDivides d b) :
    zPolyDivides d (zPolyAdd a b) := by
  obtain ⟨q1, hq1⟩ := h1; obtain ⟨q2, hq2⟩ := h2
  refine ⟨zPolyAdd q1 q2, ?_⟩
  rw [zPolyAdd_mul, ← hq1, ← hq2]
  unfold zPolyAdd; exact zPolyNormalise_eq_of_eval_complex fun z => by
    simp only [evalZPolyComplex_addRaw, evalZPolyComplex_normalise]

theorem zPolyDivides_sub {d a b : FmpzPoly} (h1 : zPolyDivides d a) (h2 : zPolyDivides d b) :
    zPolyDivides d (zPolySub a b) := by
  obtain ⟨q1, hq1⟩ := h1; obtain ⟨q2, hq2⟩ := h2
  refine ⟨zPolySub q1 q2, ?_⟩
  unfold zPolySub
  have h1' : zPolyMul (zPolySub q1 q2) d = zPolySub (zPolyMul q1 d) (zPolyMul q2 d) := by
    unfold zPolyMul zPolySub zPolyAdd
    exact zPolyNormalise_eq_of_eval_complex fun z => by
      simp only [evalZPolyComplex_mulRaw, evalZPolyComplex_addRaw, evalZPolyComplex_neg,
        evalZPolyComplex_normalise]; grind
  rw [show zPolyAdd q1 (zPolyNeg q2) = zPolySub q1 q2 from rfl, h1', ← hq1, ← hq2]
  unfold zPolySub zPolyAdd
  exact zPolyNormalise_eq_of_eval_complex fun z => by
    simp only [evalZPolyComplex_addRaw, evalZPolyComplex_neg, evalZPolyComplex_normalise]

theorem zPolyDivides_mul_left {d a : FmpzPoly} (b : FmpzPoly) (h : zPolyDivides d a) :
    zPolyDivides d (zPolyMul b a) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨zPolyMul b q, ?_⟩
  rw [zPolyMul_assoc, ← hq, zPolyMul_normalise_right, zPolyMul, zPolyNormalise_idemp]

theorem zPolyDivides_scale {d a : FmpzPoly} (c : Int) (h : zPolyDivides d a) :
    zPolyDivides d (zPolyScale c a) := by
  rw [zPolyScale_eq_mul_const]; exact zPolyDivides_mul_left [c] h

theorem zPolyDivides_refl (a : FmpzPoly) : zPolyDivides a a :=
  ⟨zPolyOne, (zPolyOne_mul a).symm⟩

theorem zPolyDivides_zero (a : FmpzPoly) : zPolyDivides a [] :=
  ⟨[], (zPolyZero_mul a).symm⟩

theorem zPolyDivides_one_of_const_unit {d : FmpzPoly} (h : zPolyDivides d zPolyOne) :
    zPolyNormalise d = [1] ∨ zPolyNormalise d = [-1] := by
  obtain ⟨q, hq⟩ := h
  have h1 : zPolyNormalise zPolyOne = [1] := rfl
  rw [h1] at hq
  have hqne : zPolyNormalise q ≠ [] := fun h0 => by
    rw [← zPolyMul_normalise_left, h0, zPolyZero_mul] at hq; simp at hq
  have hdne : zPolyNormalise d ≠ [] := fun h0 => by
    rw [← zPolyMul_normalise_right, h0, zPolyMul_zero] at hq; simp at hq
  rw [← zPolyMul_normalise_left, ← zPolyMul_normalise_right] at hq
  have hml := zPolyMul_lead_length (zPolyIsNormal_normalise q) (zPolyIsNormal_normalise d)
    hqne hdne
  rw [← hq] at hml
  have hdl : (zPolyNormalise d).length = 1 := by
    have h1' : 1 ≤ (zPolyNormalise q).length := by
      cases h' : zPolyNormalise q with | nil => exact absurd h' hqne | cons _ _ => simp
    have h2' : 1 ≤ (zPolyNormalise d).length := by
      cases h' : zPolyNormalise d with | nil => exact absurd h' hdne | cons _ _ => simp
    simp at hml; omega
  cases hnd : zPolyNormalise d with
  | nil => exact absurd hnd hdne
  | cons c cs =>
    cases cs with
    | cons _ _ => rw [hnd] at hdl; simp at hdl
    | nil =>
      have hl : zPolyLead [c] = c := by
        rw [zPolyLead_eq_getD (hnd ▸ zPolyIsNormal_normalise d) (by simp)]; rfl
      have hmul1 : zPolyLead (zPolyNormalise q) * c = 1 := by
        have := hml.2; rw [hnd, hl] at this; exact this.symm
      have hc1 : c = 1 ∨ c = -1 := by
        have habs := congrArg Int.natAbs hmul1
        rw [Int.natAbs_mul] at habs
        have hca : c.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left habs
        omega
      rcases hc1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem zPolyDivides_one_iff {d : FmpzPoly} :
    zPolyDivides d zPolyOne ↔ zPolyNormalise d = [1] ∨ zPolyNormalise d = [-1] := by
  constructor
  · exact zPolyDivides_one_of_const_unit
  · rintro (h | h)
    · exact ⟨[1], by rw [← zPolyMul_normalise_right, h]; rfl⟩
    · exact ⟨[-1], by rw [← zPolyMul_normalise_right, h]; rfl⟩

theorem zPolyIsGcd_zero_left (b : FmpzPoly) :
    let g := if zPolyLead b < 0 then zPolyNeg b else zPolyNormalise b
    zPolyIsGcd g [] b := by
  intro g
  by_cases hb : zPolyNormalise b = []
  · have hlb : zPolyLead b = 0 := by unfold zPolyLead; rw [hb]; rfl
    have hg : g = [] := by dsimp only [g]; rw [hlb]; simp [hb]
    rw [hg]; refine ⟨rfl, Or.inl rfl, zPolyDivides_refl _, ⟨[], by rw [hb]; rfl⟩,
      fun d _ hdb => ⟨[], by rw [zPolyZero_mul]; rfl⟩⟩
  · have hlb : zPolyLead b ≠ 0 := zPolyLead_ne_zero hb
    by_cases hneg : zPolyLead b < 0
    · have hg : g = zPolyNeg b := by dsimp only [g]; simp [hneg]
      rw [hg]
      have hneg_sc : zPolyNeg b = zPolyScale (-1) b := by
        unfold zPolyNeg zPolyScale
        apply zPolyNormalise_eq_of_getD; intro i
        have h1 := zPolyNeg_getD b i
        have h2 := zPolyScale_getD (-1) b i
        unfold zPolyNeg at h1; unfold zPolyScale at h2
        rw [zPolyNormalise_getD] at h1 h2
        rw [h1, h2]; omega
      have hne : zPolyNeg b ≠ [] := by
        intro h0
        rw [hneg_sc, zPolyScale_eq_mul_const] at h0
        rcases (zPolyMul_eq_zero_iff _ _).mp h0 with h2 | h2
        · simp [zPolyNormalise] at h2
        · exact hb h2
      have hlead : zPolyLead (zPolyNeg b) = -(zPolyLead b) := by
        rw [hneg_sc, zPolyScale_eq_mul_const, ← zPolyMul_normalise_right]
        have hml := zPolyMul_lead_length
          (zPolyIsNormal_of_last_ne_zero (p := [-1]) (Or.inr (by decide)))
          (zPolyIsNormal_normalise b) (by simp) hb
        rw [hml.2, zPolyLead_normalise]
        have : zPolyLead [-1] = -1 := rfl
        rw [this]; omega
      refine ⟨zPolyIsNormal_normalise _, Or.inr (by omega), zPolyDivides_zero _,
        ⟨[-1], ?_⟩, fun d _ hdb => ?_⟩
      · unfold zPolyMul
        apply zPolyNormalise_eq_of_eval_complex; intro z
        rw [evalZPolyComplex_mulRaw, evalZPolyComplex_neg]
        change _ = (CComplex.ofRat ((-1 : Int) : Rat) + z * 0) * _; grind
      · obtain ⟨q, hq⟩ := hdb
        refine ⟨zPolyNeg q, ?_⟩
        unfold zPolyNeg zPolyMul
        apply zPolyNormalise_eq_of_eval_complex; intro z
        have hnegE := evalZPolyComplex_neg b z
        unfold zPolyNeg at hnegE; rw [evalZPolyComplex_normalise] at hnegE
        rw [evalZPolyComplex_normalise, hnegE, evalZPolyComplex_mulRaw]
        change -evalZPolyComplex b z = evalZPolyComplex (zPolyNeg q) z * evalZPolyComplex d z
        rw [evalZPolyComplex_neg]
        have he := congrArg (fun p => evalZPolyComplex p z) hq
        rw [evalZPolyComplex_normalise, evalZPolyComplex_mul] at he
        rw [he]; grind
    · have hg : g = zPolyNormalise b := by dsimp only [g]; simp [hneg]
      rw [hg]
      refine ⟨zPolyIsNormal_normalise _, Or.inr (by rw [zPolyLead_normalise]; omega),
        zPolyDivides_zero _, ⟨zPolyOne, by rw [zPolyOne_mul, zPolyNormalise_idemp]⟩,
        fun d _ hdb => by obtain ⟨q, hq⟩ := hdb; exact ⟨q, by rwa [zPolyNormalise_idemp]⟩⟩

theorem zPolyIsGcd_symm {g a b : FmpzPoly} (h : zPolyIsGcd g a b) : zPolyIsGcd g b a :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, fun d hdb hda => h.2.2.2.2 d hda hdb⟩

theorem zPolyIsGcd_one_of_primitive {u : FmpzPoly} (hu : zPolyIsPrimitive u) :
    zPolyIsGcd [1] u [1] := by
  refine ⟨rfl, Or.inr (by decide), ⟨u, by rw [show [1] = zPolyOne from rfl, zPolyMul_one, ← hu.1]⟩,
    zPolyDivides_refl _, fun d _ hd1 => hd1⟩

theorem zPolyIsGcd_scale {g a b : FmpzPoly}
    (ha : zPolyNormalise a ≠ []) (hb : zPolyNormalise b ≠ [])
    (hg : zPolyIsGcd g (zPolyPrimitivePart a) (zPolyPrimitivePart b)) :
    zPolyIsGcd (zPolyScale (Nat.gcd (zPolyContent a) (zPolyContent b) : Int) g) a b := by
  have hpa := (zPolyPrimitivePart_props ha).1
  have hpb := (zPolyPrimitivePart_props hb).1
  let c := Nat.gcd (zPolyContent a) (zPolyContent b)
  have hcpos : 0 < c := Nat.gcd_pos_of_pos_left _ (zPolyContent_pos ha)
  have hcne : (c : Int) ≠ 0 := by omega
  have hgne : g ≠ [] := by
    intro h0; have := hg.2.2.1; rw [h0] at this
    obtain ⟨q, hq⟩ := this; rw [zPolyMul_zero, ← hpa.1] at hq; exact hpa.2.1 hq
  have hglead : 0 < zPolyLead g := by
    rcases hg.2.1 with h0 | hpos
    · exact absurd h0 hgne
    · exact hpos
  have hgprim : zPolyContent g = 1 := by
    obtain ⟨q, hq⟩ := hg.2.2.1
    rw [← hpa.1] at hq
    have h1 := congrArg zPolyContent hq
    rw [hpa.2.2.1, zPolyContent_mul] at h1
    exact Nat.eq_one_of_mul_eq_one_left h1.symm
  have hcglead : 0 < zPolyLead (zPolyScale (c : Int) g) := by
    rw [zPolyScale_eq_mul_const]
    have hml := zPolyMul_lead_length
      (zPolyIsNormal_of_last_ne_zero (p := [(c : Int)]) (Or.inr (by simpa using hcne)))
      hg.1 (by simp) hgne
    rw [hml.2]; have : zPolyLead [(c : Int)] = (c : Int) := by
      rw [zPolyLead_eq_getD (zPolyIsNormal_of_last_ne_zero (p := [(c : Int)])
        (Or.inr (by simpa using hcne))) (by simp)]; rfl
    rw [this]; exact Int.mul_pos (by omega) hglead
  have hdvd_side : ∀ x : FmpzPoly, zPolyNormalise x ≠ [] →
      (c : Int) ∣ (zPolyContent x : Int) → zPolyDivides g (zPolyPrimitivePart x) →
      zPolyDivides (zPolyScale (c : Int) g) x := by
    intro x _ hcd hgx
    obtain ⟨k, hk⟩ := hcd
    obtain ⟨q, hq⟩ := hgx
    rw [← zPolyPrimitivePart_normal x] at hq
    have hsx := zPolyScale_content_primitivePart x; dsimp only at hsx
    let dx : Int := if zPolyLead x < 0 then -(zPolyContent x : Int) else (zPolyContent x : Int)
    change zPolyScale dx (zPolyPrimitivePart x) = zPolyNormalise x at hsx
    have hdx : ∃ k' : Int, dx = k' * (c : Int) := by
      dsimp only [dx]; split
      · exact ⟨-k, by rw [hk]; rw [Int.neg_mul, Int.mul_comm]⟩
      · exact ⟨k, by rw [hk]; rw [Int.mul_comm]⟩
    obtain ⟨k', hk'⟩ := hdx
    refine ⟨zPolyScale k' q, ?_⟩
    rw [← hsx, hq, ← zPolyScale_mul_left, ← zPolyScale_mul_right, zPolyScale_scale, ← hk']
  refine ⟨zPolyIsNormal_normalise _, Or.inr hcglead,
    hdvd_side a ha (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) hg.2.2.1,
    hdvd_side b hb (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) hg.2.2.2.1,
    fun d hda hdb => ?_⟩
  by_cases hd0 : zPolyNormalise d = []
  · exfalso; obtain ⟨q, hq⟩ := hda; rw [← zPolyMul_normalise_right, hd0, zPolyMul_zero] at hq
    exact ha hq
  · have hcd_a : zPolyContent d ∣ zPolyContent a := by
      obtain ⟨q, hq⟩ := hda
      have h1 := congrArg zPolyContent hq
      rw [zPolyContent_normalise, zPolyContent_mul] at h1
      exact ⟨zPolyContent q, by rw [Nat.mul_comm]; exact h1⟩
    have hcd_b : zPolyContent d ∣ zPolyContent b := by
      obtain ⟨q, hq⟩ := hdb
      have h1 := congrArg zPolyContent hq
      rw [zPolyContent_normalise, zPolyContent_mul] at h1
      exact ⟨zPolyContent q, by rw [Nat.mul_comm]; exact h1⟩
    have hcd_c : zPolyContent d ∣ c := Nat.dvd_gcd hcd_a hcd_b
    have hpd := (zPolyPrimitivePart_props hd0).1
    have hpd_a : zPolyDivides (zPolyPrimitivePart d) (zPolyPrimitivePart a) :=
      zPolyDivides_primitivePart hpd ha (zPolyDivides_trans (zPolyDivides_of_primitivePart_divides
        (zPolyDivides_refl _)) hda)
    have hpd_b : zPolyDivides (zPolyPrimitivePart d) (zPolyPrimitivePart b) :=
      zPolyDivides_primitivePart hpd hb (zPolyDivides_trans (zPolyDivides_of_primitivePart_divides
        (zPolyDivides_refl _)) hdb)
    obtain ⟨q, hq⟩ := hg.2.2.2.2 (zPolyPrimitivePart d) hpd_a hpd_b
    rw [← hg.1] at hq
    obtain ⟨k, hk⟩ := hcd_c
    have hsd := zPolyScale_content_primitivePart d; dsimp only at hsd
    let dd : Int := if zPolyLead d < 0 then -(zPolyContent d : Int) else (zPolyContent d : Int)
    change zPolyScale dd (zPolyPrimitivePart d) = zPolyNormalise d at hsd
    have hkc : ∃ k' : Int, (c : Int) = k' * dd := by
      dsimp only [dd]; split
      · exact ⟨-(k : Int), by rw [hk, Int.natCast_mul]; rw [Int.neg_mul_neg, Int.mul_comm]⟩
      · exact ⟨(k : Int), by rw [hk, Int.natCast_mul, Int.mul_comm]⟩
    obtain ⟨k', hk'⟩ := hkc
    refine ⟨zPolyScale k' q, ?_⟩
    unfold zPolyScale
    rw [zPolyNormalise_idemp]
    change zPolyScale (c : Int) g = zPolyMul (zPolyScale k' q) d
    rw [hq, ← zPolyMul_normalise_right (zPolyScale k' q) d, ← hsd, ← zPolyScale_mul_left,
      ← zPolyScale_mul_right, zPolyScale_scale, ← hk']

theorem zPolyIsGcd_of_pseudoRem {u v r : FmpzPoly}
    (hu : zPolyIsPrimitive u) (hv : zPolyIsPrimitive v)
    (hpr : zPolyPseudoRemSpec r u v) :
    (r = [] → zPolyIsGcd v u v) ∧
    (r ≠ [] → ∀ g, zPolyIsGcd g v (zPolyPrimitivePart r) → zPolyIsGcd g u v) := by
  obtain ⟨_, hrnorm, _, q, hq⟩ := hpr
  rw [← hu.1, ← hv.1] at hq
  let e := if u.length < v.length then 0 else u.length - v.length + 1
  change zPolyScale (polyIntPow (zPolyLead v) e) u = zPolyAdd (zPolyMul q v) r at hq
  have hlb_ne : zPolyLead v ≠ 0 := by have := hv.2.2.2; omega
  have hpow_ne : polyIntPow (zPolyLead v) e ≠ 0 := by
    rw [polyIntPow_eq_pow]; exact Int.pow_ne_zero hlb_ne
  constructor
  · intro hr0
    subst hr0
    rw [zPolyAdd_zero] at hq
    unfold zPolyMul at hq; rw [zPolyNormalise_idemp] at hq
    have hvu : zPolyDivides v u :=
      zPolyDivides_of_scale_divides hpow_ne hv ⟨q, by
        unfold zPolyScale; rw [zPolyNormalise_idemp]; exact hq⟩
    exact ⟨hv.1, Or.inr hv.2.2.2, hvu, zPolyDivides_refl v, fun d _ hdv => hdv⟩
  · intro hrne g hg
    have hrneN : zPolyNormalise r ≠ [] := by rwa [← hrnorm]
    have hpr_p := (zPolyPrimitivePart_props hrneN).1
    have hgu : zPolyDivides g u := by
      have hgv := hg.2.2.1
      have hgr : zPolyDivides g r := zPolyDivides_of_primitivePart_divides hg.2.2.2.1
      have hgp : zPolyIsPrimitive g := by
        have hgne : g ≠ [] := fun h0 => by
          obtain ⟨q', hq'⟩ := hgv; rw [h0, zPolyMul_zero, ← hv.1] at hq'; exact hv.2.1 hq'
        have hgl : 0 < zPolyLead g := by
          rcases hg.2.1 with h0 | hpos
          · exact absurd h0 hgne
          · exact hpos
        obtain ⟨q', hq'⟩ := hgv; rw [← hv.1] at hq'
        have h1 := congrArg zPolyContent hq'; rw [hv.2.2.1, zPolyContent_mul] at h1
        exact ⟨hg.1, hgne, Nat.eq_one_of_mul_eq_one_left h1.symm, hgl⟩
      have hsc : zPolyDivides g (zPolyScale (polyIntPow (zPolyLead v) e) u) := by
        rw [hq]; exact zPolyDivides_add (zPolyDivides_mul_left q hgv) hgr
      exact zPolyDivides_of_scale_divides hpow_ne hgp hsc
    refine ⟨hg.1, hg.2.1, hgu, hg.2.2.1, fun d hdu hdv => ?_⟩
    by_cases hd0 : zPolyNormalise d = []
    · exfalso; obtain ⟨q', hq'⟩ := hdv
      rw [← zPolyMul_normalise_right, hd0, zPolyMul_zero, ← hv.1] at hq'; exact hv.2.1 hq'
    · have hdc : zPolyContent d = 1 := by
        obtain ⟨q', hq'⟩ := hdv; rw [← hv.1] at hq'
        have h1 := congrArg zPolyContent hq'; rw [hv.2.2.1, zPolyContent_mul] at h1
        exact Nat.eq_one_of_mul_eq_one_left h1.symm
      have hd_r : zPolyDivides d r := by
        have h1 : zPolyDivides d (zPolySub (zPolyScale (polyIntPow (zPolyLead v) e) u)
            (zPolyMul q v)) :=
          zPolyDivides_sub (zPolyDivides_scale _ hdu) (zPolyDivides_mul_left q hdv)
        have heq : zPolySub (zPolyScale (polyIntPow (zPolyLead v) e) u) (zPolyMul q v) = r := by
          rw [hq]
          have := zPolyNormalise_eq_of_eval_complex
            (a := zPolySub (zPolyAdd (zPolyMul q v) r) (zPolyMul q v)) (b := r) fun z => by
              rw [evalZPolyComplex_sub, evalZPolyComplex_add]; grind
          rw [← hrnorm] at this
          simpa [zPolySub, zPolyAdd, zPolyNormalise_idemp] using this
        rwa [heq] at h1
      have hpd := (zPolyPrimitivePart_props hd0).1
      have hd_eq : zPolyDivides (zPolyPrimitivePart d) d ∧ zPolyDivides d (zPolyPrimitivePart d) :=
        by
          have hsd := zPolyScale_content_primitivePart d; dsimp only at hsd
          rw [hdc] at hsd
          by_cases hl : zPolyLead d < 0
          · simp only [hl, ↓reduceIte] at hsd
            refine ⟨⟨[-1], by rw [← zPolyScale_eq_mul_const]; exact hsd.symm⟩,
              ⟨[-1], ?_⟩⟩
            rw [← zPolyPrimitivePart_normal d, ← zPolyMul_normalise_right [-1] d, ← hsd,
              ← zPolyScale_eq_mul_const, zPolyScale_scale,
              show (-1 : Int) * -(1 : Nat) = 1 by decide, zPolyScale_one,
              ← zPolyPrimitivePart_normal d]
          · simp only [hl, ↓reduceIte] at hsd
            change zPolyScale 1 (zPolyPrimitivePart d) = zPolyNormalise d at hsd
            rw [zPolyScale_one, ← zPolyPrimitivePart_normal d] at hsd
            exact ⟨⟨[1], by rw [show [1] = zPolyOne from rfl, zPolyOne_mul,
                ← zPolyPrimitivePart_normal d, hsd]⟩,
              ⟨[1], by rw [show [1] = zPolyOne from rfl, zPolyOne_mul, ← hsd,
                ← zPolyPrimitivePart_normal d]⟩⟩
      have hpd_pr : zPolyDivides (zPolyPrimitivePart d) (zPolyPrimitivePart r) :=
        zPolyDivides_primitivePart hpd hrneN (zPolyDivides_trans hd_eq.1 hd_r)
      exact zPolyDivides_trans hd_eq.2 (hg.2.2.2.2 (zPolyPrimitivePart d)
        (zPolyDivides_trans hd_eq.1 hdv) hpd_pr)

/-! ## 3. Euclidean `Q[x]` GCD & Ring-Theoretic Modular GCD Soundness -/

theorem zPolyModCongr_refl (p : Nat) (a : FmpzPoly) : zPolyModCongr p a a :=
  fun _ => rfl

theorem zPolyModCongr_symm {p : Nat} {a b : FmpzPoly} (h : zPolyModCongr p a b) :
    zPolyModCongr p b a :=
  fun i => (h i).symm

theorem zPolyModCongr_trans {p : Nat} {a b c : FmpzPoly}
    (h1 : zPolyModCongr p a b) (h2 : zPolyModCongr p b c) : zPolyModCongr p a c :=
  fun i => (h1 i).trans (h2 i)

theorem zPolyModCongr_add {p : Nat} {a1 a2 b1 b2 : FmpzPoly}
    (ha : zPolyModCongr p a1 a2) (hb : zPolyModCongr p b1 b2) :
    zPolyModCongr p (zPolyAdd a1 b1) (zPolyAdd a2 b2) := by
  intro i; rw [zPolyAdd_getD, zPolyAdd_getD, int_add_emod, ha i, hb i, ← int_add_emod]

theorem zPolyModCongr_sub {p : Nat} {a1 a2 b1 b2 : FmpzPoly}
    (ha : zPolyModCongr p a1 a2) (hb : zPolyModCongr p b1 b2) :
    zPolyModCongr p (zPolySub a1 b1) (zPolySub a2 b2) := by
  intro i; rw [zPolySub_getD, zPolySub_getD, int_sub_emod, ha i, hb i, ← int_sub_emod]

theorem zPolyModCongr_mul {p : Nat} {a1 a2 b1 b2 : FmpzPoly}
    (ha : zPolyModCongr p a1 a2) (hb : zPolyModCongr p b1 b2) :
    zPolyModCongr p (zPolyMul a1 b1) (zPolyMul a2 b2) := by
  intro k
  rw [zPolyMul_getD, zPolyMul_getD, intSum_emod,
    intSum_emod (f := fun i => a2.getD i 0 * b2.getD (k - i) 0) (p := (p : Int))]
  congr 1; apply intSum_congr; intro i _
  rw [int_mul_emod, ha i, hb (k - i), ← int_mul_emod]

/-- **Ring-Theoretic Modular GCD Degree Upper Bound (`modular_gcd_deg_bound`):**
Works over ANY ring `Z/pZ` with `p > 1` (NO `Nat.Prime p` required!).
If `g ≡ S * u + T * v (mod p)` is monic mod `p` of degree `d = g.length - 1`, `lc(u)` is a unit
mod `p`, and `D` divides both `u` and `v` in `Z[x]`, then `D.length ≤ g.length`! -/
public theorem modular_gcd_deg_bound {p : Nat} (_hp : 1 < p)
    {u v g S T D : FmpzPoly} {invU : Int}
    (hu : zPolyIsNormal u) (hune : u ≠ [])
    (hD : zPolyIsNormal D)
    (hunitU : (zPolyLead u * invU).emod (p : Int) = 1)
    (_hglen : 1 ≤ g.length)
    (hgMonic : (g.getD (g.length - 1) 0).emod (p : Int) = 1)
    (hgAbove : ∀ i, g.length ≤ i → (g.getD i 0).emod (p : Int) = 0)
    (hbez : zPolyModCongr p g (zPolyAdd (zPolyMul S u) (zPolyMul T v)))
    (hDu : zPolyDivides D u) (hDv : zPolyDivides D v) :
    D.length ≤ g.length := by
  obtain ⟨Q1, hQ1⟩ := hDu
  obtain ⟨Q2, hQ2⟩ := hDv
  rw [← hu] at hQ1
  have hDne : D ≠ [] := fun h0 => by rw [h0, zPolyMul_zero] at hQ1; exact hune hQ1
  have hQ1ne : zPolyNormalise Q1 ≠ [] := fun h0 => by
    rw [← zPolyMul_normalise_left, h0, zPolyZero_mul] at hQ1; exact hune hQ1
  have hml := zPolyMul_lead_length (zPolyIsNormal_normalise Q1) hD hQ1ne hDne
  rw [zPolyMul_normalise_left, ← hQ1] at hml
  -- `lc(D)` is a unit mod `p`: `lc(D) * (lc(Q1) * invU) ≡ 1 (mod p)`
  have hunitD : (zPolyLead D * (zPolyLead (zPolyNormalise Q1) * invU)).emod (p : Int) = 1 := by
    have h1 : zPolyLead D * (zPolyLead (zPolyNormalise Q1) * invU) = zPolyLead u * invU := by
      rw [hml.2]; grind
    rw [h1]; exact hunitU
  -- Cancellation of `lc(D)` mod `p`: `p ∣ c * lc(D) → p ∣ c`
  have hcancelD : ∀ c : Int, (c * zPolyLead D).emod (p : Int) = 0 → c.emod (p : Int) = 0 := by
    intro c hc
    have h1 : ((c * zPolyLead D) * (zPolyLead (zPolyNormalise Q1) * invU)).emod (p : Int) = 0 := by
      rw [int_mul_emod, hc, Int.zero_mul, int_zero_emod]
    have h2 : (c * (zPolyLead D * (zPolyLead (zPolyNormalise Q1) * invU))).emod (p : Int) =
        c.emod (p : Int) := by
      rw [int_mul_emod, hunitD, Int.mul_one, int_emod_emod]
    rw [Int.mul_assoc] at h1; rw [← h2, h1]
  let K := zPolyAdd (zPolyMul S Q1) (zPolyMul T Q2)
  have hKD : zPolyModCongr p g (zPolyMul K D) := by
    have hEq : zPolyAdd (zPolyMul S u) (zPolyMul T v) = zPolyMul K D := by
      rw [hQ1, ← zPolyMul_normalise_right T v, hQ2, ← zPolyMul_assoc, ← zPolyMul_assoc,
        ← zPolyAdd_mul]
    rw [← hEq]; exact hbez
  -- `K` has some coefficient nonzero mod `p` (otherwise `g ≡ 0 mod p`, contradicting `g[d] ≡ 1`)
  have hK_nz : ∃ i < K.length, (K.getD i 0).emod (p : Int) ≠ 0 := by
    apply Classical.byContradiction; intro hno
    have hall0 : ∀ i, (K.getD i 0).emod (p : Int) = 0 := fun i => by
      by_cases hi : i < K.length
      · exact Classical.byContradiction fun hne => hno ⟨i, hi, hne⟩
      · rw [list_getD_eq_zero_of_le (by omega), int_zero_emod]
    have h0 := hKD (g.length - 1)
    rw [hgMonic, zPolyMul_getD, intSum_emod] at h0
    have hsum0 : intSum (fun r => (K.getD r 0 * D.getD (g.length - 1 - r) 0).emod (p : Int))
        (g.length - 1 + 1) = 0 := by
      rw [intSum_congr (g := fun _ => 0), intSum_zero]
      intro r _; rw [int_mul_emod, hall0 r, Int.zero_mul, int_zero_emod]
    rw [hsum0, int_zero_emod] at h0; omega
  -- Pick the maximal index `k < K.length` with `K[k] ≢ 0 (mod p)`
  have hmax_K : ∀ n : Nat, (∃ i < n, (K.getD i 0).emod (p : Int) ≠ 0) →
      ∃ k < n, (K.getD k 0).emod (p : Int) ≠ 0 ∧
        ∀ i, k < i → i < n → (K.getD i 0).emod (p : Int) = 0 := by
    intro n; induction n with
    | zero => rintro ⟨_, hi, _⟩; omega
    | succ m ih =>
      intro hex
      by_cases hm : (K.getD m 0).emod (p : Int) ≠ 0
      · exact ⟨m, by omega, hm, fun _ h1 h2 => by omega⟩
      · have hm0 : (K.getD m 0).emod (p : Int) = 0 :=
          Classical.byContradiction fun h => hm h
        obtain ⟨i, him, hne⟩ := hex
        have him' : i < m := by
          by_cases he : i = m
          · subst he; exact absurd hm0 hne
          · omega
        obtain ⟨k, hkm, hkne, hprev⟩ := ih ⟨i, him', hne⟩
        refine ⟨k, by omega, hkne, fun j hj1 hj2 => ?_⟩
        by_cases hjm : j = m
        · subst hjm; exact hm0
        · exact hprev j hj1 (by omega)
  obtain ⟨k, hkl, hknz, hkabove⟩ := hmax_K K.length hK_nz
  have hk_all_above : ∀ i, k < i → (K.getD i 0).emod (p : Int) = 0 := fun i hi => by
    by_cases hil : i < K.length
    · exact hkabove i hi hil
    · rw [list_getD_eq_zero_of_le (by omega), int_zero_emod]
  have hDpos : 1 ≤ D.length := by cases D with | nil => exact absurd rfl hDne | cons _ _ => simp
  let top := k + (D.length - 1)
  have htop_nz : ((zPolyMul K D).getD top 0).emod (p : Int) ≠ 0 := by
    rw [zPolyMul_getD, intSum_emod]
    have hsing : intSum (fun r => (K.getD r 0 * D.getD (top - r) 0).emod (p : Int)) (top + 1) =
        (K.getD k 0 * D.getD (D.length - 1) 0).emod (p : Int) := by
      rw [intSum_single (fun r => (K.getD r 0 * D.getD (top - r) 0).emod (p : Int))
        (idx := k) (by omega)]
      · rw [show top - k = D.length - 1 by omega]
      · intro r hr hne
        by_cases hrk : k < r
        · rw [int_mul_emod, hk_all_above r hrk, Int.zero_mul, int_zero_emod]
        · have hge : D.length ≤ top - r := by omega
          rw [list_getD_eq_zero_of_le hge, Int.mul_zero, int_zero_emod]
    rw [hsing, int_emod_emod, ← zPolyLead_eq_getD hD hDne]
    intro h0; exact hknz (hcancelD (K.getD k 0) h0)
  have htop_lt : top < g.length := Classical.byContradiction fun hge => by
    have h0 := hKD top
    rw [hgAbove top (by omega)] at h0
    exact htop_nz h0.symm
  omega

/-! ## `#assert_std3` Verification Guards -/

#assert_std3 zPolyContent_mul
#assert_std3 zPolyDivides_of_scale_divides
#assert_std3 zPolyIsGcd_scale
#assert_std3 zPolyIsGcd_of_pseudoRem
#assert_std3 modular_gcd_deg_bound

end

end LeanQbe.T.Examples.Flint.Proofs
