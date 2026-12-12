/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
import Init.Omega

/-!
# Complex Vieta & Multivariate Leading-Term Algebra (`Flint/Proofs/CaFieldVietaMath.lean`)

Pure algebra lemmas (Parts 1 & 2) factored out of `CaFieldVieta.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

public section

/-! ## 1. Complex Vieta & Multivariate Leading-Term Identity Lemmas -/

/-- Horner evaluation of a complex polynomial `cs` (low-to-high degree). -/
def evalCPolyV : List CComplex → CComplex → CComplex
  | [], _ => (0, 0)
  | c :: cs, z => c + z * evalCPolyV cs z

theorem evalCPolyV_ofQPoly (P : FmpqPoly) (z : CComplex) :
    evalCPolyV (P.map CComplex.ofRat) z = evalQPolyC P z := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, evalCPolyV, evalQPolyC, ih]; rfl

/-- Synthetic division of `cs` by `(X - r)`. -/
def divLinC : List CComplex → CComplex → List CComplex
  | [], _ => []
  | [_], _ => []
  | _ :: c1 :: cs, r =>
    let q := divLinC (c1 :: cs) r
    (c1 + r * q.headD (0, 0)) :: q

theorem divLinC_length (cs : List CComplex) (r : CComplex) :
    (divLinC cs r).length = cs.length - 1 := by
  match cs with
  | [] => rfl
  | [_] => rfl
  | _ :: c1 :: rest =>
    simp only [divLinC, List.length_cons]
    have ih := divLinC_length (c1 :: rest) r
    simp only [List.length_cons] at ih ⊢; omega

theorem divLinC_last (cs : List CComplex) (r : CComplex) (h : 2 ≤ cs.length) :
    (divLinC cs r).getD (cs.length - 2) (0, 0) = cs.getD (cs.length - 1) (0, 0) := by
  match cs with
  | [_, c1] =>
    simp only [divLinC, List.length_cons, List.length_nil, List.headD_nil]
    change c1 + r * 0 = c1; grind
  | c0 :: c1 :: c2 :: rest =>
    have ih := divLinC_last (c1 :: c2 :: rest) r (by simp)
    have h1 : (c1 :: c2 :: rest).length - 2 = rest.length := by simp
    have h2 : (c1 :: c2 :: rest).length - 1 = rest.length + 1 := by simp
    rw [h1, h2] at ih
    have h3 : (divLinC (c0 :: c1 :: c2 :: rest) r).getD ((c0 :: c1 :: c2 :: rest).length - 2)
      (0, 0) =
        (divLinC (c1 :: c2 :: rest) r).getD rest.length (0, 0) := by
      simp only [divLinC, List.length_cons]
      rw [show rest.length + 1 + 1 + 1 - 2 = rest.length + 1 by omega]
      rfl
    have h4 : (c0 :: c1 :: c2 :: rest).getD ((c0 :: c1 :: c2 :: rest).length - 1) (0, 0) =
        (c1 :: c2 :: rest).getD (rest.length + 1) (0, 0) := by
      simp only [List.length_cons]
      rw [show rest.length + 1 + 1 + 1 - 1 = rest.length + 2 by omega]
      rfl
    rw [h3, h4]; exact ih

theorem divLinC_head_rem (cs : List CComplex) (r : CComplex) :
    ∀ (c0 : CComplex),
      evalCPolyV (c0 :: cs) r = c0 + r * (divLinC (c0 :: cs) r).headD (0, 0) := by
  induction cs with
  | nil =>
    intro c0; simp only [evalCPolyV, divLinC, List.headD_nil]
  | cons c1 rest ih =>
    intro c0
    have h := ih c1
    simp only [evalCPolyV, divLinC, List.headD_cons] at h ⊢
    rw [h]

theorem divLinC_eval (cs : List CComplex) (r z : CComplex) :
    evalCPolyV cs z = (z - r) * evalCPolyV (divLinC cs r) z + evalCPolyV cs r := by
  match cs with
  | [] => simp only [evalCPolyV, divLinC]; change (0 : CComplex) = (z - r) * 0 + 0; grind
  | [c0] =>
    simp only [evalCPolyV, divLinC]
    change c0 + z * 0 = (z - r) * 0 + (c0 + r * 0); grind
  | c0 :: c1 :: rest =>
    have ih := divLinC_eval (c1 :: rest) r z
    have hhd := divLinC_head_rem rest r c1
    simp only [evalCPolyV, divLinC] at ih hhd ⊢
    rw [ih, hhd]; grind

/-- Reconstruct `cs` from `q = divLinC cs r` when `evalCPolyV cs r = 0`:
`cs[i] = q[i - 1] - r * q[i]` (with out-of-range = 0). -/
theorem divLinC_coeff (cs : List CComplex) (r : CComplex) (h0 : evalCPolyV cs r = (0, 0)) :
    ∀ i, i < cs.length →
      cs.getD i (0, 0) =
        (if i = 0 then (0, 0) else (divLinC cs r).getD (i - 1) (0, 0)) -
        r * (divLinC cs r).getD i (0, 0) := by
  match cs with
  | [] => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
  | [c0] =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp only [evalCPolyV] at h0
    simp only [divLinC, List.getD_cons_zero, List.getD_nil, ↓reduceIte]
    change c0 + r * 0 = 0 at h0; change c0 = 0 - r * 0; grind
  | c0 :: c1 :: rest =>
    intro i hi
    cases i with
    | zero =>
      have hhd := divLinC_head_rem (c1 :: rest) r c0
      rw [h0] at hhd
      simp only [divLinC, List.getD_cons_zero, ↓reduceIte] at hhd ⊢
      change (0 : CComplex) = c0 + r * (c1 + r * (divLinC (c1 :: rest) r).headD 0) at hhd
      change c0 = 0 - r * (c1 + r * (divLinC (c1 :: rest) r).headD 0); grind
    | succ i' =>
      cases i' with
      | zero =>
        simp only [divLinC, List.getD_cons_succ, List.getD_cons_zero, Nat.add_sub_cancel]
        have hne : ¬((1 : Nat) = 0) := by omega
        simp only [hne, ↓reduceIte]
        cases hq : divLinC (c1 :: rest) r with
        | nil =>
          simp only [List.headD_nil, List.getD_nil]
          change c1 = c1 + r * 0 - r * 0; grind
        | cons q0 qs =>
          simp only [List.headD_cons, List.getD_cons_zero]
          change c1 = c1 + r * q0 - r * q0; grind
      | succ i'' =>
        have hlt : i'' + 1 < (c1 :: rest).length := by simp at hi ⊢; omega
        have hrec := divLinC_coeff_tail (c1 :: rest) r (i'' + 1) (by omega) hlt
        have hne : ¬(i'' + 1 + 1 = 0) := by omega
        simp only [divLinC, List.getD_cons_succ, Nat.add_sub_cancel, hne, ↓reduceIte] at hrec ⊢
        exact hrec
where
  divLinC_coeff_tail : ∀ (xs : List CComplex) (r : CComplex) (k : Nat),
      1 ≤ k → k < xs.length →
      xs.getD k (0, 0) = (divLinC xs r).getD (k - 1) (0, 0) - r * (divLinC xs r).getD k (0, 0)
    | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
    | [_], _, k, h1, hk => by simp at hk; omega
    | _ :: c1 :: rest, r, k, h1, hk => by
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          simp only [divLinC, List.getD_cons_succ, List.getD_cons_zero, Nat.add_sub_cancel]
          cases divLinC (c1 :: rest) r with
          | nil =>
            simp only [List.headD_nil, List.getD_nil]; change c1 = c1 + r * 0 - r * 0; grind
          | cons q0 qs =>
            simp only [List.headD_cons, List.getD_cons_zero]; change c1 = c1 + r * q0 - r * q0
            grind
        | succ k'' =>
          have hlt : k'' + 1 < (c1 :: rest).length := by simp at hk ⊢; omega
          have ih := divLinC_coeff_tail (c1 :: rest) r (k'' + 1) (by omega) hlt
          simp only [divLinC, List.getD_cons_succ, Nat.add_sub_cancel] at ih ⊢
          exact ih

/-- A complex polynomial of length `≤ n` vanishing at `n` consecutive integers `s, s+1, ..., s+n-1`
has all coefficients equal to `0`. -/
theorem evalCPolyV_zero_of_consec :
    ∀ (n s : Nat) (cs : List CComplex), cs.length ≤ n →
      (∀ k, k < n → evalCPolyV cs (CComplex.ofRat ((s + k : Nat) : Rat)) = (0, 0)) →
      ∀ i, i < cs.length → cs.getD i (0, 0) = (0, 0) := by
  intro n
  induction n with
  | zero => intro _ cs hle _ i hi; omega
  | succ n ih =>
    intro s cs hle hall
    have h0 : evalCPolyV cs (CComplex.ofRat (s : Rat)) = (0, 0) := by
      simpa using hall 0 (Nat.succ_pos n)
    have hq0 : ∀ i, i < (divLinC cs (CComplex.ofRat (s : Rat))).length →
        (divLinC cs (CComplex.ofRat (s : Rat))).getD i (0, 0) = (0, 0) := by
      apply ih (s + 1) _ (by rw [divLinC_length]; omega)
      intro k hk
      have hk1 := hall (k + 1) (by omega)
      have hev := divLinC_eval cs (CComplex.ofRat (s : Rat))
        (CComplex.ofRat ((s + (k + 1) : Nat) : Rat))
      rw [h0, hk1] at hev
      have hmul : (CComplex.ofRat ((s + (k + 1) : Nat) : Rat) - CComplex.ofRat (s : Rat)) *
          evalCPolyV (divLinC cs (CComplex.ofRat (s : Rat)))
            (CComplex.ofRat ((s + (k + 1) : Nat) : Rat)) = (0, 0) := by
        have h0' : ∀ x : CComplex, x + (0, 0) = x := fun x => by change x + 0 = x; grind
        rw [h0'] at hev; exact hev.symm
      have hne : CComplex.ofRat ((s + (k + 1) : Nat) : Rat) - CComplex.ofRat (s : Rat) ≠ (0, 0) :=
        by
        intro heq
        have h1 : CComplex.ofRat ((s + (k + 1) : Nat) : Rat) = CComplex.ofRat (s : Rat) := by
          have := congrArg (· + CComplex.ofRat (s : Rat)) heq; grind
        have h2 : ((s + (k + 1) : Nat) : Rat) = (s : Rat) :=
          CReal.ofRat_inj.mp (congrArg Prod.fst h1)
        have h3 : s + (k + 1) = s := by
          have := congrArg Rat.num h2
          simp only [Rat.num_natCast] at this; omega
        omega
      rcases CComplex.cMul_eq_zero_iff.mp hmul with hz | hz
      · exact absurd hz hne
      · rwa [show s + 1 + k = s + (k + 1) by omega]
    intro i hi
    rw [divLinC_coeff cs (CComplex.ofRat (s : Rat)) h0 i hi]
    have hq_all : ∀ j, (divLinC cs (CComplex.ofRat (s : Rat))).getD j (0, 0) = (0, 0) := fun j => by
      by_cases hj : j < (divLinC cs (CComplex.ofRat (s : Rat))).length
      · exact hq0 j hj
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hq_all i]
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]; change (0 : CComplex) - _ * 0 = 0; grind
    · simp only [hi0, ↓reduceIte, hq_all (i - 1)]; change (0 : CComplex) - _ * 0 = 0; grind

theorem evalCPolyV_eq_zero_of_forall (cs : List CComplex)
    (hall : ∀ z : CComplex, evalCPolyV cs z = (0, 0)) :
    ∀ i, i < cs.length → cs.getD i (0, 0) = (0, 0) :=
  evalCPolyV_zero_of_consec cs.length 0 cs (Nat.le_refl _) (fun _ _ => hall _)

theorem evalCPolyV_eq_cSum (cs : List CComplex) (z : CComplex) :
    evalCPolyV cs z = cSum (fun i => cs.getD i (0, 0) * caComplexPow z i) cs.length := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [evalCPolyV, List.length_cons, ih]
    have hshift : ∀ (f : Nat → CComplex) (k : Nat),
        cSum f (k + 1) = f 0 + cSum (fun j => f (j + 1)) k := fun f k => by
      induction k with
      | zero => simp only [cSum]; change (0 : CComplex) + f 0 = f 0 + 0; grind
      | succ t iht =>
        change cSum f (t + 1) + f (t + 1) = f 0 + (cSum (fun j => f (j + 1)) t + f (t + 1))
        rw [iht]; grind
    rw [hshift, List.getD_cons_zero]
    have hpow0 : caComplexPow z 0 = (1, 0) := rfl
    rw [hpow0, cSum_mul_left]
    have hcon : cSum (fun j => z * (rest.getD j (0, 0) * caComplexPow z j)) rest.length =
        cSum (fun j => (c :: rest).getD (j + 1) (0, 0) * caComplexPow z (j + 1)) rest.length := by
      apply cSum_congr; intro j _
      simp only [List.getD_cons_succ, caComplexPow]
      change z * (rest.getD j 0 * caComplexPow z j) = rest.getD j 0 * (caComplexPow z j * z); grind
    rw [hcon]; change c + _ = c * 1 + _; grind

/-- **Complex Vieta Theorem**: for any monic complex polynomial `cs` of degree `n` (`cs.length = n +
1`,
`cs[n] = 1`) vanishing at `n` distinct complex roots `rs[0..n-1]`,
`cs[n - d] = prodLinCoeff (fun i => rs.getD i (0, 0)) n d` for all `d ≤ n`. -/
theorem vieta_prodLinCoeffC :
    ∀ (n : Nat) (rs : List CComplex) (cs : List CComplex),
      rs.length = n → cs.length = n + 1 → cs.getD n (0, 0) = (1, 0) →
      (∀ i, i < n → evalCPolyV cs (rs.getD i (0, 0)) = (0, 0)) →
      (∀ i j, i < j → j < n → rs.getD i (0, 0) ≠ rs.getD j (0, 0)) →
      ∀ d, d ≤ n → cs.getD (n - d) (0, 0) = prodLinCoeff (fun i => rs.getD i (0, 0)) n d := by
  intro n
  induction n with
  | zero =>
    intro rs cs _ _ hmon _ _ d hd
    have hd0 : d = 0 := by omega
    subst hd0; simpa [prodLinCoeff] using hmon
  | succ n ih =>
    intro rs cs hrs hcs hmon hroots hdist d hd
    have hrn : evalCPolyV cs (rs.getD n (0, 0)) = (0, 0) := hroots n (Nat.lt_succ_self n)
    let q := divLinC cs (rs.getD n (0, 0))
    have hqLen : q.length = n + 1 := by simp only [q, divLinC_length, hcs]; omega
    have hqMon : q.getD n (0, 0) = (1, 0) := by
      have h := divLinC_last cs (rs.getD n (0, 0)) (by omega)
      simp only [hcs] at h; simpa [q] using h.trans hmon
    have hqRoots : ∀ i, i < n → evalCPolyV q (rs.getD i (0, 0)) = (0, 0) := by
      intro i hi
      have hev := divLinC_eval cs (rs.getD n (0, 0)) (rs.getD i (0, 0))
      rw [hroots i (by omega), hrn] at hev
      have hmul : (rs.getD i (0, 0) - rs.getD n (0, 0)) * evalCPolyV q (rs.getD i (0, 0)) =
        (0, 0) := by
        have h0' : ∀ x : CComplex, x + (0, 0) = x := fun x => by change x + 0 = x; grind
        rw [h0'] at hev; exact hev.symm
      have hne : rs.getD i (0, 0) - rs.getD n (0, 0) ≠ (0, 0) := by
        intro heq
        apply hdist i n hi (Nat.lt_succ_self n)
        have := congrArg (· + rs.getD n (0, 0)) heq; grind
      rcases CComplex.cMul_eq_zero_iff.mp hmul with hz | hz
      · exact absurd hz hne
      · exact hz
    have htakeGetD : ∀ i, i < n → (rs.take n).getD i (0, 0) = rs.getD i (0, 0) := fun i hi => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
    have hqEq : ∀ d', d' ≤ n → q.getD (n - d') (0, 0) =
        prodLinCoeff (fun i => (rs.take n).getD i (0, 0)) n d' :=
      ih (rs.take n) q (by rw [List.length_take, hrs]; omega) hqLen hqMon
        (fun i hi => by rw [htakeGetD i hi]; exact hqRoots i hi)
        (fun i j hij hj => by
          rw [htakeGetD i (Nat.lt_trans hij hj), htakeGetD j hj]
          exact hdist i j hij (by omega))
    have hprodTake : ∀ k d', k ≤ n →
        prodLinCoeff (fun i => (rs.take n).getD i (0, 0)) k d' =
        prodLinCoeff (fun i => rs.getD i (0, 0)) k d' := by
      intro k
      induction k with
      | zero => intro d' _; cases d' <;> rfl
      | succ k' ihk =>
        intro d' hk
        cases d' with
        | zero => rfl
        | succ d'' =>
          simp only [prodLinCoeff]
          rw [ihk (d'' + 1) (by omega), ihk d'' (by omega), htakeGetD k' (Nat.lt_of_succ_le hk)]
    have hcoeff := divLinC_coeff cs (rs.getD n (0, 0)) hrn (n + 1 - d) (by omega)
    cases d with
    | zero =>
      simp only [Nat.sub_zero, prodLinCoeff]; exact hmon
    | succ d' =>
      simp only [prodLinCoeff]
      have h1 : n + 1 - (d' + 1) = n - d' := by omega
      rw [h1] at hcoeff ⊢
      rw [hcoeff]
      by_cases hdn : d' = n
      · subst hdn
        simp only [Nat.sub_self, ↓reduceIte]
        have hq0 := hqEq d' (Nat.le_refl d')
        rw [Nat.sub_self, hprodTake d' d' (Nat.le_refl d')] at hq0
        have hgt :=
          prodLinCoeff_eq_zero_of_gt (fun i => rs.getD i (0, 0)) d' (d' + 1) (Nat.lt_succ_self d')
        rw [hq0, hgt]
      · have hne0 : n - d' ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        have hsub : n - d' - 1 = n - (d' + 1) := by omega
        rw [hsub]
        have hq1 := hqEq (d' + 1) (by omega)
        have hq2 := hqEq d' (by omega)
        rw [hprodTake n (d' + 1) (Nat.le_refl n)] at hq1
        rw [hprodTake n d' (Nat.le_refl n)] at hq2
        rw [hq1, hq2]

/-- Scaling `prodLinCoeff` by a constant `c : CComplex`:
`prodLinCoeff (fun i => c * y i) k d = caComplexPow c d * prodLinCoeff y k d`. -/
theorem prodLinCoeff_scale (c : CComplex) (y : Nat → CComplex) :
    ∀ k d, prodLinCoeff (fun i => c * y i) k d = caComplexPow c d * prodLinCoeff y k d := by
  intro k
  induction k with
  | zero =>
    intro d; cases d with
    | zero => simp only [prodLinCoeff, caComplexPow]; change (1 : CComplex) = 1 * 1; grind
    | succ d' => simp only [prodLinCoeff]; change (0 : CComplex) = _ * 0; grind
  | succ k' ih =>
    intro d; cases d with
    | zero => simp only [prodLinCoeff, caComplexPow]; change (1 : CComplex) = 1 * 1; grind
    | succ d' =>
      simp only [prodLinCoeff, caComplexPow]
      rw [ih (d' + 1), ih d']
      change (caComplexPow c (d' + 1) * prodLinCoeff y k' (d' + 1) -
        c * y k' * (caComplexPow c d' * prodLinCoeff y k' d')) =
        caComplexPow c d' * c * (prodLinCoeff y k' (d' + 1) - y k' * prodLinCoeff y k' d')
      have hcp : caComplexPow c (d' + 1) = caComplexPow c d' * c := rfl
      rw [hcp]; grind

/-- Complex scaled Vieta corollary matching `ca_field_build_ideal_vieta` verbatim. -/
theorem prodLinCoeff_eq_scaled_vietaC (P : FmpqPoly) (rs : List CComplex) (D : Int)
    (hdist : ∀ i j, i < j → j < rs.length → rs.getD i (0, 0) ≠ rs.getD j (0, 0))
    (hlen : P.length = rs.length + 1) (hmon : qPolyIsMonic P)
    (hroots : ∀ i, i < rs.length → evalQPolyC P (rs.getD i (0, 0)) = (0, 0))
    (d : Nat) (hd : d ≤ rs.length) :
    let y : Nat → CComplex := fun i => CComplex.ofRat (D : Rat) * rs.getD i (0, 0)
    CComplex.ofRat (((D ^ d : Int) : Rat) * P.getD (rs.length - d) 0) =
      prodLinCoeff y rs.length d := by
  intro y
  have hmapGetD : ∀ i, i < P.length →
      (P.map CComplex.ofRat).getD i (0, 0) = CComplex.ofRat (P.getD i 0) := fun i hi => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
  have hv := vieta_prodLinCoeffC rs.length rs (P.map CComplex.ofRat) rfl
    (by simp [hlen])
    (by
      have hld : P.getD rs.length 0 = 1 := by
        have hq := hmon.2.2
        unfold qPolyLead at hq
        rw [← hmon.1] at hq
        have hlast : ∀ (xs : List Rat), polyLastD xs 0 = xs.getD (xs.length - 1) 0 := fun xs => by
          induction xs with
          | nil => rfl
          | cons a as ih =>
            cases as with
            | nil => rfl
            | cons b bs =>
              simp only [polyLastD] at ih ⊢
              rw [ih]; simp only [List.length_cons, Nat.add_sub_cancel]; rfl
        rw [hlast, hlen, Nat.add_sub_cancel] at hq; exact hq
      rw [hmapGetD rs.length (by omega), hld]; rfl)
    (fun i hi => by rw [evalCPolyV_ofQPoly]; exact hroots i hi) hdist d hd
  have hpow : caComplexPow (CComplex.ofRat (D : Rat)) d = CComplex.ofRat ((D ^ d : Int) : Rat) := by
    clear hv hd
    induction d with
    | zero =>
      simp only [caComplexPow, Int.pow_zero, Rat.intCast_one]
      exact CComplex.ext CReal.ofRat_one.symm rfl
    | succ d' ih =>
      simp only [caComplexPow, Int.pow_succ, Rat.intCast_mul]
      change caComplexPow (CComplex.ofRat (D : Rat)) d' * CComplex.ofRat (D : Rat) =
        CComplex.ofRat (((D ^ d' : Int) : Rat) * (D : Rat))
      rw [ih]; exact (CComplex.ofRat_mul ((D ^ d' : Int) : Rat) (D : Rat)).symm
  rw [show y = fun i => CComplex.ofRat (D : Rat) * rs.getD i (0, 0) from rfl,
      prodLinCoeff_scale, hpow, ← hv, hmapGetD (rs.length - d) (by omega)]
  exact CComplex.ofRat_mul ((D ^ d : Int) : Rat) (P.getD (rs.length - d) 0)

/-! ## 2. Multivariate Evaluation Identity & Vieta Generator Monicity -/

theorem mpolyExpCmp_trans : ∀ {a b c : MpolyExp},
    mpolyExpCmp a b = .gt → mpolyExpCmp b c = .gt → mpolyExpCmp a c = .gt
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, _, h1, _ => by cases h1
  | _ :: _, [], [], _, h2 => by cases h2
  | _ :: _, [], _ :: _, _, h2 => by cases h2
  | _ :: _, _ :: _, [], _, _ => rfl
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [mpolyExpCmp] at h1 h2 ⊢
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte] at h1; cases h1
    · simp only [hab, ↓reduceIte] at h1
      by_cases hbc : b < c
      · simp only [hbc, ↓reduceIte] at h2; cases h2
      · simp only [hbc, ↓reduceIte] at h2
        by_cases hba : b < a
        · have hca : c < a := by omega
          have hac : ¬(a < c) := by omega
          simp only [hac, hca, ↓reduceIte]
        · simp only [hba, ↓reduceIte] at h1
          have habEq : a = b := by omega
          subst habEq
          by_cases hcb : c < a
          · have hac : ¬(a < c) := by omega
            simp only [hac, hcb, ↓reduceIte]
          · simp only [hcb, ↓reduceIte] at h2
            have hac : ¬(a < c) := by omega
            simp only [hac, hcb, ↓reduceIte]
            exact mpolyExpCmp_trans h1 h2

theorem mpolyExpCmp_irrefl : ∀ (a : MpolyExp), mpolyExpCmp a a ≠ .gt
  | [] => by simp [mpolyExpCmp]
  | a :: as => by
    simp only [mpolyExpCmp, Nat.lt_irrefl, ↓reduceIte]
    exact mpolyExpCmp_irrefl as

theorem mpolyTermsSorted_head_gtC : ∀ {t : MpolyTerm} {rest : List MpolyTerm},
    mpolyTermsSorted (t :: rest) → ∀ u ∈ rest, mpolyExpCmp t.exp u.exp = .gt
  | _, [], _, _, hu => by cases hu
  | t, u0 :: rest, ⟨hgt, hs⟩, u, hu => by
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact hgt
    · exact mpolyExpCmp_trans hgt (mpolyTermsSorted_head_gtC hs u hmem)

theorem mpolyTermsSorted_filter (f : MpolyTerm → Bool) :
    ∀ {ts : List MpolyTerm}, mpolyTermsSorted ts → mpolyTermsSorted (ts.filter f)
  | [], _ => trivial
  | t :: rest, hs => by
    have hst : mpolyTermsSorted rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hs.2
    have ih := mpolyTermsSorted_filter f hst
    simp only [List.filter_cons]
    cases hf : f t with
    | false => exact ih
    | true =>
      cases hrf : rest.filter f with
      | nil => trivial
      | cons u us =>
        rw [hrf] at ih
        refine ⟨mpolyTermsSorted_head_gtC hs u ?_, ih⟩
        have hmem : u ∈ rest.filter f := by rw [hrf]; exact List.mem_cons_self
        exact (List.mem_filter.mp hmem).1

theorem evalMpolyCTerms_append (ts1 ts2 : List MpolyTerm) (v : Nat → CComplex) :
    (ts1 ++ ts2).foldl
      (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
        (evalMonomialCAux v 0 t.exp))) (0, 0) =
    CComplex.cAdd
      (ts1.foldl (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
        (evalMonomialCAux v 0 t.exp))) (0, 0))
      (ts2.foldl (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
        (evalMonomialCAux v 0 t.exp))) (0, 0)) := by
  have hshift : ∀ (ts : List MpolyTerm) (init : CComplex),
      ts.foldl (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
        (evalMonomialCAux v 0 t.exp))) init =
      CComplex.cAdd init (ts.foldl (fun acc t => CComplex.cAdd acc (CComplex.cMul
        (CComplex.ofRat (t.coeff : Rat)) (evalMonomialCAux v 0 t.exp))) (0, 0)) := by
    intro ts
    induction ts with
    | nil => intro init; change init = init + 0; grind
    | cons t rest ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, ih (CComplex.cAdd (0, 0) _)]
      change (init + _) + _ = init + ((0 + _) + _); grind
  rw [List.foldl_append, hshift]

theorem evalMpolyC_cons (nv : Nat) (t : MpolyTerm) (ts : List MpolyTerm) (v : Nat → CComplex) :
    evalMpolyC ⟨nv, t :: ts⟩ v =
      CComplex.cAdd (CComplex.cMul (CComplex.ofRat (t.coeff : Rat)) (evalMonomialCAux v 0 t.exp))
        (evalMpolyC ⟨nv, ts⟩ v) := by
  have h := evalMpolyCTerms_append [t] ts v
  simp only [List.singleton_append, List.foldl_cons, List.foldl_nil] at h
  change (t :: ts).foldl (fun acc t => CComplex.cAdd acc (CComplex.cMul
    (CComplex.ofRat (t.coeff : Rat)) (evalMonomialCAux v 0 t.exp))) (0, 0) =
    CComplex.cAdd (CComplex.cMul (CComplex.ofRat (t.coeff : Rat)) (evalMonomialCAux v 0 t.exp))
      (ts.foldl (fun acc t => CComplex.cAdd acc (CComplex.cMul
        (CComplex.ofRat (t.coeff : Rat)) (evalMonomialCAux v 0 t.exp))) (0, 0))
  simp only [List.foldl_cons]
  rw [h]
  have hz : ∀ a b : CComplex, CComplex.cAdd (CComplex.cAdd (0, 0) a) b = CComplex.cAdd a b :=
    fun a b => by change (0 + a) + b = a + b; grind
  exact hz _ _

theorem evalMonomialCAux_cons (v : Nat → CComplex) (i : Nat) (e0 : Nat) (es : List Nat) :
    evalMonomialCAux v i (e0 :: es) =
      CComplex.cMul (caComplexPow (v i) e0) (evalMonomialCAux v (i + 1) es) := rfl

theorem evalMonomialCAux_shift (v : Nat → CComplex) :
    ∀ (i : Nat) (es : List Nat),
      evalMonomialCAux v (i + 1) es = evalMonomialCAux (fun j => v (j + 1)) i es
  | _, [] => rfl
  | i, e :: es => by
    simp only [evalMonomialCAux]
    rw [evalMonomialCAux_shift v (i + 1) es]

theorem evalMonomialCAux_scale (t : CComplex) (w : Nat → CComplex) :
    ∀ (i : Nat) (es : List Nat),
      evalMonomialCAux (fun j => t * w j) i es =
        caComplexPow t (es.foldl (· + ·) 0) * evalMonomialCAux w i es := by
  have hpow_mul : ∀ (a b : CComplex) (k : Nat),
      caComplexPow (a * b) k = caComplexPow a k * caComplexPow b k := by
    intro a b k
    induction k with
    | zero => simp only [caComplexPow]; change (1 : CComplex) = 1 * 1; grind
    | succ k' ih =>
      simp only [caComplexPow]
      change caComplexPow (a * b) k' * (a * b) = (caComplexPow a k' * a) * (caComplexPow b k' * b)
      rw [ih]; grind
  have hpow_add : ∀ (a : CComplex) (m n : Nat),
      caComplexPow a (m + n) = caComplexPow a m * caComplexPow a n := by
    intro a m n
    induction n with
    | zero => simp only [Nat.add_zero, caComplexPow]; change caComplexPow a m = _ * 1; grind
    | succ n' ih =>
      rw [← Nat.add_assoc]; simp only [caComplexPow]
      change caComplexPow a (m + n') * a = caComplexPow a m * (caComplexPow a n' * a)
      rw [ih]; grind
  have hfold_add : ∀ (es : List Nat) (acc : Nat),
      es.foldl (· + ·) acc = acc + es.foldl (· + ·) 0 := by
    intro es
    induction es with
    | nil => intro acc; simp
    | cons e rest ih =>
      intro acc; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + e), ih e]; omega
  intro i es
  induction es generalizing i with
  | nil =>
    simp only [evalMonomialCAux, List.foldl_nil, caComplexPow]; change (1 : CComplex) = 1 * 1; grind
  | cons e rest ih =>
    simp only [evalMonomialCAux, List.foldl_cons, Nat.zero_add]
    rw [hfold_add rest e, hpow_mul, hpow_add, ih (i + 1)]
    change (caComplexPow t e * caComplexPow (w i) e) *
      (caComplexPow t (rest.foldl (· + ·) 0) * evalMonomialCAux w (i + 1) rest) =
      (caComplexPow t e * caComplexPow t (rest.foldl (· + ·) 0)) *
      (caComplexPow (w i) e * evalMonomialCAux w (i + 1) rest)
    grind

theorem evalMpolyC_group_key (nv : Nat) (ts : List MpolyTerm) (key : MpolyTerm → Nat)
    (v : Nat → CComplex) (x : CComplex) (w : MpolyTerm → CComplex) (M : Nat)
    (hBnd : ∀ t ∈ ts, key t < M)
    (hFactor : ∀ t ∈ ts,
      CComplex.cMul (CComplex.ofRat (t.coeff : Rat)) (evalMonomialCAux v 0 t.exp) =
      w t * caComplexPow x (key t)) :
    evalMpolyC ⟨nv, ts⟩ v =
      evalCPolyV ((List.range M).map (fun d =>
        (ts.filter (fun t => key t == d)).foldl (fun acc t => CComplex.cAdd acc (w t)) (0, 0))) x :=
          by
  rw [evalCPolyV_eq_cSum, List.length_map, List.length_range]
  have hcSum_eq :
      cSum (fun i => ((List.range M).map (fun d =>
          (ts.filter (fun t => key t == d)).foldl (fun acc t => CComplex.cAdd acc (w t))
            (0, 0))).getD i (0, 0) *
          caComplexPow x i) M =
      cSum
        (fun d =>
          (ts.filter (fun t => key t == d)).foldl (fun acc t => CComplex.cAdd acc (w t)) (0, 0) *
          caComplexPow x d) M := by
    apply cSum_congr; intro d hd
    have hget : ((List.range M).map (fun d =>
        (ts.filter (fun t => key t == d)).foldl (fun acc t => CComplex.cAdd acc (w t))
          (0, 0))).getD d (0, 0) =
        (ts.filter (fun t => key t == d)).foldl (fun acc t => CComplex.cAdd acc (w t)) (0, 0) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hd, Option.map_some, Option.getD_some]
    rw [hget]
  rw [hcSum_eq]; clear hcSum_eq
  induction ts with
  | nil =>
    have hcon : cSum (fun d => ([].filter (fun t => key t == d)).foldl
        (fun acc t => CComplex.cAdd acc (w t)) (0, 0) * caComplexPow x d) M = (0, 0) := by
      clear hBnd hFactor; induction M with
      | zero => rfl
      | succ m ihm =>
        simp only [cSum, List.filter_nil, List.foldl_nil] at ihm ⊢
        rw [ihm]; change (0 : CComplex) + 0 * _ = 0; grind
    rw [hcon]; rfl
  | cons t rest ih =>
    rw [evalMpolyC_cons, hFactor t List.mem_cons_self,
        ih (fun u hu => hBnd u (List.mem_cons_of_mem _ hu))
           (fun u hu => hFactor u (List.mem_cons_of_mem _ hu))]
    have hfold_cons : ∀ (l : List MpolyTerm) (u : MpolyTerm),
        (u :: l).foldl (fun acc a => CComplex.cAdd acc (w a)) (0, 0) =
        w u + l.foldl (fun acc a => CComplex.cAdd acc (w a)) (0, 0) := by
      intro l u
      have hsh : ∀ (xs : List MpolyTerm) (init : CComplex),
          xs.foldl (fun acc a => CComplex.cAdd acc (w a)) init =
          init + xs.foldl (fun acc a => CComplex.cAdd acc (w a)) (0, 0) := by
        intro xs; induction xs with
        | nil => intro init; change init = init + 0; grind
        | cons a as iha =>
          intro init; simp only [List.foldl_cons]
          rw [iha, iha (CComplex.cAdd (0, 0) (w a))]
          change (init + w a) + _ = init + ((0 + w a) + _); grind
      simp only [List.foldl_cons]
      rw [hsh]; change (0 + w u) + _ = w u + _; grind
    have hsingle := cSum_single (fun d => if key t == d then w t * caComplexPow x d else (0, 0))
      (idx := key t) (hBnd t List.mem_cons_self)
      (fun j _ hne => by
        have hbf : (key t == j) = false := beq_false_of_ne (Ne.symm hne)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; rfl)
    simp only [beq_self_eq_true, ↓reduceIte] at hsingle
    have hadd : ∀ a b : CComplex, CComplex.cAdd a b = a + b := fun _ _ => rfl
    rw [hadd, ← hsingle, ← cSum_add]
    apply cSum_congr; intro d _
    simp only [List.filter_cons]
    cases hkd : (key t == d) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (0 : CComplex) + _ = _; grind
    | true =>
      simp only [↓reduceIte, hfold_cons]
      change w t * caComplexPow x d + _ * caComplexPow x d = (w t + _) * caComplexPow x d; grind

/-- **Multivariate Polynomial Identity Theorem**: a canonical `FmpzMpoly` vanishing on all
`v : Nat → CComplex` has `terms = []`. -/
theorem mpoly_eval_zero_imp_nil :
    ∀ (nv : Nat) (P : FmpzMpoly), P.nvars = nv → mpolyIsCanonical P →
      (∀ v : Nat → CComplex, evalMpolyC P v = (0, 0)) → P.terms = [] := by
  intro nv
  induction nv with
  | zero =>
    intro P hnv hcan hall
    cases hts : P.terms with
    | nil => rfl
    | cons t rest =>
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons t2 _ =>
          have h1 : t.exp = [] := List.eq_nil_of_length_eq_zero (by
            have := (hcan.1 t (by rw [hts]; exact List.mem_cons_self)).2; omega)
          have h2 : t2.exp = [] := List.eq_nil_of_length_eq_zero (by
            have :=
              (hcan.1 t2 (by rw [hts]; exact List.mem_cons_of_mem _ List.mem_cons_self)).2; omega)
          have hgt := hcan.2; rw [hts] at hgt
          simp only [mpolyTermsSorted, h1, h2] at hgt; cases hgt.1
      subst hrest
      have h0 := hall (fun _ => (0, 0))
      have he : t.exp = [] := List.eq_nil_of_length_eq_zero (by
        have := (hcan.1 t (by rw [hts]; exact List.mem_cons_self)).2; omega)
      unfold evalMpolyC at h0
      rw [hts] at h0
      simp only [List.foldl_cons, List.foldl_nil, he, evalMonomialCAux] at h0
      have hc0 : t.coeff = 0 := by
        have h1 : CComplex.ofRat (t.coeff : Rat) = (0, 0) := by
          have hz : ∀ x : CComplex, CComplex.cAdd (0, 0) (CComplex.cMul x (1, 0)) = x := fun x => by
            change (0 : CComplex) + x * 1 = x; grind
          change CComplex.cAdd (0, 0) (CComplex.cMul (CComplex.ofRat (t.coeff : Rat)) (1, 0)) =
            (0, 0) at h0
          rwa [hz] at h0
        have h2 : CReal.ofRat (t.coeff : Rat) = CReal.ofRat 0 := by
          rw [CReal.ofRat_zero]; exact congrArg Prod.fst h1
        have h3 : (t.coeff : Rat) = 0 := CReal.ofRat_inj.mp h2
        have := congrArg Rat.num h3; simpa using this
      exact absurd hc0 (hcan.1 t (by rw [hts]; exact List.mem_cons_self)).1
  | succ nv' ih =>
    intro P hnv hcan hall
    let M := P.terms.foldl (fun acc t => max acc (t.exp.headD 0 + 1)) 0
    have hM : ∀ t ∈ P.terms, t.exp.headD 0 < M := by
      have haux : ∀ (ts : List MpolyTerm) (acc : Nat),
          acc ≤ ts.foldl (fun a t => max a (t.exp.headD 0 + 1)) acc ∧
          ∀ t ∈ ts, t.exp.headD 0 < ts.foldl (fun a t => max a (t.exp.headD 0 + 1)) acc := by
        intro ts; induction ts with
        | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
        | cons u us ihu =>
          intro acc; simp only [List.foldl_cons]
          obtain ⟨hle, hmem⟩ := ihu (max acc (u.exp.headD 0 + 1))
          refine ⟨Nat.le_trans (Nat.le_max_left _ _) hle, fun t ht => ?_⟩
          rcases List.mem_cons.mp ht with rfl | hm
          · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_right _ _) hle)
          · exact hmem t hm
      exact (haux P.terms 0).2
    have hslice_nil : ∀ d, d < M → (P.terms.filter (fun t => t.exp.headD 0 == d)) = [] := by
      intro d hd
      let Pd : FmpzMpoly := ⟨nv', (P.terms.filter (fun t => t.exp.headD 0 == d)).map
        (fun t => ⟨t.coeff, t.exp.tail⟩)⟩
      have hPd_can : mpolyIsCanonical Pd := by
        refine ⟨fun u hu => ?_, ?_⟩
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
          have htp := (List.mem_filter.mp ht).1
          obtain ⟨hc, hl⟩ := hcan.1 t htp
          exact ⟨hc, by simp [Pd, hl, hnv]⟩
        · have hf := mpolyTermsSorted_filter (fun t => t.exp.headD 0 == d) hcan.2
          have hmap : ∀ (ts : List MpolyTerm), mpolyTermsSorted ts →
              (∀ t ∈ ts, t.exp.headD 0 = d ∧ t.exp.length = nv' + 1) →
              mpolyTermsSorted (ts.map (fun t => ⟨t.coeff, t.exp.tail⟩)) := by
            intro ts; induction ts with
            | nil => intro _ _; trivial
            | cons a rest ihr =>
              intro hs hall'
              cases rest with
              | nil => trivial
              | cons b bs =>
                refine ⟨?_, ihr hs.2 (fun t ht => hall' t (List.mem_cons_of_mem _ ht))⟩
                obtain ⟨ha0, hal⟩ := hall' a List.mem_cons_self
                obtain ⟨hb0, hbl⟩ := hall' b (List.mem_cons_of_mem _ List.mem_cons_self)
                cases hae : a.exp with
                | nil => rw [hae] at hal; simp at hal
                | cons a0 as =>
                  cases hbe : b.exp with
                  | nil => rw [hbe] at hbl; simp at hbl
                  | cons b0 bs' =>
                    rw [hae] at ha0; rw [hbe] at hb0
                    simp only [List.headD_cons] at ha0 hb0
                    have hgt := hs.1; rw [hae, hbe] at hgt
                    simp only [mpolyExpCmp, ha0, hb0, Nat.lt_irrefl, ↓reduceIte] at hgt
                    simpa [hae, hbe] using hgt
          exact hmap _ hf (fun t ht =>
            ⟨beq_iff_eq.mp (List.mem_filter.mp ht).2, by
                rw [(hcan.1 t (List.mem_filter.mp ht).1).2, hnv]⟩)
      have hPd_zero : ∀ w : Nat → CComplex, evalMpolyC Pd w = (0, 0) := by
        intro w
        have hpoly0 : ∀ x : CComplex, evalCPolyV ((List.range M).map (fun d' =>
            (P.terms.filter (fun t => t.exp.headD 0 == d')).foldl
              (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
                (evalMonomialCAux w 0 t.exp.tail))) (0, 0))) x = (0, 0) := by
          intro x
          let v : Nat → CComplex := fun j => if j = 0 then x else w (j - 1)
          have hgrp := evalMpolyC_group_key P.nvars P.terms (fun t => t.exp.headD 0) v x
            (fun t =>
              CComplex.cMul (CComplex.ofRat (t.coeff : Rat)) (evalMonomialCAux w 0 t.exp.tail))
            M hM (fun t ht => by
              have hl : t.exp.length = nv' + 1 := by rw [(hcan.1 t ht).2, hnv]
              cases he : t.exp with
              | nil => rw [he] at hl; simp at hl
              | cons e0 es =>
                simp only [List.headD_cons, List.tail_cons, evalMonomialCAux_cons,
                  evalMonomialCAux_shift]
                have hv0 : v 0 = x := rfl
                have hvs : (fun j => v (j + 1)) = w := by funext j; rfl
                rw [hv0, hvs]
                change CComplex.ofRat (t.coeff : Rat) *
                  (caComplexPow x e0 * evalMonomialCAux w 0 es) =
                  CComplex.ofRat (t.coeff : Rat) * evalMonomialCAux w 0 es * caComplexPow x e0
                grind)
          rw [← hgrp]; exact hall v
        have hd0 := evalCPolyV_eq_zero_of_forall _ hpoly0 d (by simp [hd])
        have hget : ((List.range M).map (fun d' =>
            (P.terms.filter (fun t => t.exp.headD 0 == d')).foldl
              (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
                (evalMonomialCAux w 0 t.exp.tail))) (0, 0))).getD d (0, 0) =
            evalMpolyC Pd w := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hd, Option.map_some, Option.getD_some]
          unfold evalMpolyC Pd; simp only [List.foldl_map]; rfl
        rwa [hget] at hd0
      have hnil := ih Pd rfl hPd_can hPd_zero
      simpa [Pd] using hnil
    cases hts : P.terms with
    | nil => rfl
    | cons t rest =>
      have htM := hM t (by rw [hts]; exact List.mem_cons_self)
      have hfil := hslice_nil (t.exp.headD 0) htM
      have hmem : t ∈ P.terms.filter (fun u => u.exp.headD 0 == t.exp.headD 0) :=
        List.mem_filter.mpr ⟨by rw [hts]; exact List.mem_cons_self, beq_self_eq_true _⟩
      rw [hfil] at hmem; cases hmem

theorem completeHomogEval_scale (t : CComplex) (w : Nat → CComplex) (n : Nat) :
    ∀ m j, completeHomogEval (fun i => t * w i) n m j =
      caComplexPow t j * completeHomogEval w n m j := by
  intro m
  induction m with
  | zero =>
    intro j; cases j with
    | zero => simp only [completeHomogEval, caComplexPow]; change (1 : CComplex) = 1 * 1; grind
    | succ j' => simp only [completeHomogEval]; change (0 : CComplex) = _ * 0; grind
  | succ m' ihm =>
    intro j
    induction j with
    | zero => simp only [completeHomogEval, caComplexPow]; change (1 : CComplex) = 1 * 1; grind
    | succ j' ihj =>
      simp only [completeHomogEval, ihm (j' + 1), ihj, caComplexPow]
      change caComplexPow t j' * t * completeHomogEval w n m' (j' + 1) +
        t * w (n - 1 - m') * (caComplexPow t j' * completeHomogEval w n (m' + 1) j') =
        caComplexPow t j' * t * (completeHomogEval w n m' (j' + 1) +
          w (n - 1 - m') * completeHomogEval w n (m' + 1) j')
      grind

theorem completeHomogEval_indep_lt (v1 v2 : Nat → CComplex) (n : Nat) :
    ∀ m j, m ≤ n → (∀ i, n - m ≤ i → i < n → v1 i = v2 i) →
      completeHomogEval v1 n m j = completeHomogEval v2 n m j := by
  intro m
  induction m with
  | zero => intro j _ _; cases j <;> simp [completeHomogEval]
  | succ m' ihm =>
    intro j hm h
    induction j with
    | zero => simp [completeHomogEval]
    | succ j' ihj =>
      simp only [completeHomogEval]
      rw [ihm (j' + 1) (by omega) (fun i h1 h2 => h i (by omega) h2), ihj,
          h (n - 1 - m') (by omega) (by omega)]

theorem completeHomogEval_single (x : CComplex) (n k : Nat) (hk : k < n) :
    ∀ m j, m ≤ n - k →
      completeHomogEval (fun i => if i = k then x else (0, 0)) n m j =
        if m = n - k then caComplexPow x j else (if j = 0 then (1, 0) else (0, 0)) := by
  intro m
  induction m with
  | zero =>
    intro j _
    have hne : ¬(0 = n - k) := by omega
    simp only [hne, ↓reduceIte]; cases j <;> simp [completeHomogEval]
  | succ m' ihm =>
    intro j hm
    induction j with
    | zero =>
      simp only [completeHomogEval, caComplexPow, ↓reduceIte]; split <;> rfl
    | succ j' ihj =>
      simp only [completeHomogEval]
      have hlt : ¬(m' = n - k) := by omega
      have h1 := ihm (j' + 1) (by omega)
      simp only [hlt, ↓reduceIte, Nat.succ_ne_zero] at h1
      rw [h1, ihj]
      by_cases htop : m' + 1 = n - k
      · have hidx : n - 1 - m' = k := by omega
        simp only [htop, hidx, ↓reduceIte, caComplexPow]
        change (0 : CComplex) + x * caComplexPow x j' = caComplexPow x j' * x; grind
      · have hidx : ¬(n - 1 - m' = k) := by omega
        simp only [htop, hidx, ↓reduceIte, Nat.succ_ne_zero]
        change (0 : CComplex) + 0 * _ = 0; grind


theorem cComplex_sub_self_zero (a : CComplex) : a - a = (0, 0) := by
  change a - a = 0; grind

theorem cComplex_eq_of_sub_zero {a b : CComplex} (h : a - b = (0, 0)) : a = b := by
  change a - b = 0 at h; grind

theorem evalCPolyV_sub_range (lhsC rhsC : List CComplex) (M : Nat) (z : CComplex)
    (hL : lhsC.length = M) (hR : rhsC.length = M) :
    evalCPolyV ((List.range M).map (fun j => lhsC.getD j (0, 0) - rhsC.getD j (0, 0))) z =
      evalCPolyV lhsC z - evalCPolyV rhsC z := by
  rw [evalCPolyV_eq_cSum, evalCPolyV_eq_cSum, evalCPolyV_eq_cSum, List.length_map,
      List.length_range, hL, hR]
  have hlin : ∀ (f1 f2 : Nat → CComplex) (m : Nat),
      cSum (fun i => f1 i - f2 i) m = cSum f1 m - cSum f2 m := by
    intro f1 f2 m; induction m with
    | zero => simp only [cSum]; change (0 : CComplex) = 0 - 0; grind
    | succ m' ihm => simp only [cSum, ihm]; grind
  rw [← hlin]; apply cSum_congr; intro j hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]; grind

theorem mpoly_vieta_deg_le (g : FmpzMpoly) (q : Nat → CComplex) (n k : Nat)
    (hnv : g.nvars = n) (hcan : mpolyIsCanonical g)
    (heval : ∀ v : Nat → CComplex, evalMpolyC g v =
      cSum (fun j => q (n - (k + 1) + j) * completeHomogEval v n (n - k) j) (k + 2)) :
    ∀ u ∈ g.terms, u.exp.foldl (· + ·) 0 ≤ k + 1 := by
  intro u hu
  let M := max (k + 2) (g.terms.foldl (fun a t => max a (t.exp.foldl (· + ·) 0 + 1)) 0)
  have hM : ∀ t ∈ g.terms, t.exp.foldl (· + ·) 0 < M := by
    have haux : ∀ (ts : List MpolyTerm) (acc : Nat),
        acc ≤ ts.foldl (fun a t => max a (t.exp.foldl (· + ·) 0 + 1)) acc ∧
        ∀ t ∈ ts,
          t.exp.foldl (· + ·) 0 < ts.foldl (fun a t => max a (t.exp.foldl (· + ·) 0 + 1)) acc := by
      intro ts; induction ts with
      | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
      | cons a as iha =>
        intro acc; simp only [List.foldl_cons]
        obtain ⟨hle, hmem⟩ := iha (max acc (a.exp.foldl (· + ·) 0 + 1))
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) hle, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | hm
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_right _ _) hle)
        · exact hmem t hm
    intro t ht
    exact Nat.lt_of_lt_of_le ((haux g.terms 0).2 t ht) (Nat.le_max_right _ _)
  by_cases hgt : k + 1 < u.exp.foldl (· + ·) 0
  · exfalso
    let d := u.exp.foldl (· + ·) 0
    let Pd : FmpzMpoly := ⟨n, g.terms.filter (fun t => t.exp.foldl (· + ·) 0 == d)⟩
    have hPd_can : mpolyIsCanonical Pd :=
      ⟨fun t ht => by
        have h1 := hcan.1 t (List.mem_filter.mp ht).1
        exact ⟨h1.1, by simp [Pd, h1.2, hnv]⟩,
       mpolyTermsSorted_filter _ hcan.2⟩
    have hPd_zero : ∀ w : Nat → CComplex, evalMpolyC Pd w = (0, 0) := by
      intro w
      let rhsC : List CComplex := (List.range M).map (fun j =>
        if j < k + 2 then q (n - (k + 1) + j) * completeHomogEval w n (n - k) j else (0, 0))
      let lhsC : List CComplex := (List.range M).map (fun j =>
        (g.terms.filter (fun t => t.exp.foldl (· + ·) 0 == j)).foldl
          (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
            (evalMonomialCAux w 0 t.exp))) (0, 0))
      let diffC : List CComplex := (List.range M).map (fun j =>
        lhsC.getD j (0, 0) - rhsC.getD j (0, 0))
      have hdiff0 : ∀ z : CComplex, evalCPolyV diffC z = (0, 0) := by
        intro z
        have hL := evalMpolyC_group_key g.nvars g.terms (fun t => t.exp.foldl (· + ·) 0)
          (fun i => z * w i) z
          (fun t => CComplex.cMul (CComplex.ofRat (t.coeff : Rat)) (evalMonomialCAux w 0 t.exp))
          M hM (fun t _ => by
            rw [evalMonomialCAux_scale]
            change CComplex.ofRat (t.coeff : Rat) *
              (caComplexPow z (t.exp.foldl (· + ·) 0) * evalMonomialCAux w 0 t.exp) =
              CComplex.ofRat (t.coeff : Rat) * evalMonomialCAux w 0 t.exp *
                caComplexPow z (t.exp.foldl (· + ·) 0); grind)
        have hR : cSum (fun j => q (n - (k + 1) + j) *
            completeHomogEval (fun i => z * w i) n (n - k) j) (k + 2) = evalCPolyV rhsC z := by
          rw [evalCPolyV_eq_cSum, List.length_map, List.length_range]
          have hMge : k + 2 ≤ M := Nat.le_max_left _ _
          have hcut : ∀ (m : Nat), k + 2 ≤ m → m ≤ M →
              cSum (fun j => rhsC.getD j (0, 0) * caComplexPow z j) m =
              cSum (fun j => rhsC.getD j (0, 0) * caComplexPow z j) (k + 2) := by
            intro m hm hmM; induction m with
            | zero => omega
            | succ m' ihm =>
              by_cases hEq : m' + 1 = k + 2
              · rw [hEq]
              · simp only [cSum, ihm (by omega) (by omega)]
                have hnot : ¬(m' < k + 2) := by omega
                have h0 : rhsC.getD m' (0, 0) = (0, 0) := by
                  simp only [rhsC, List.getD_eq_getElem?_getD, List.getElem?_map,
                    List.getElem?_range (by omega : m' < M), Option.map_some, Option.getD_some,
                    hnot, ↓reduceIte]
                rw [h0]; change _ + 0 * _ = _; grind
          rw [hcut M hMge (Nat.le_refl M)]
          apply cSum_congr; intro j hj
          have hjM : j < M := Nat.lt_of_lt_of_le hj hMge
          have hget : rhsC.getD j (0, 0) =
              q (n - (k + 1) + j) * completeHomogEval w n (n - k) j := by
            simp only [rhsC, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hjM, Option.map_some, Option.getD_some, hj, ↓reduceIte]
          rw [hget, completeHomogEval_scale]; grind
        rw [evalCPolyV_sub_range lhsC rhsC M z (by simp [lhsC]) (by simp [rhsC]),
            ← hL, ← hR, heval (fun i => z * w i)]
        exact cComplex_sub_self_zero _
      have hdM : d < M := hM u hu
      have hd0 := evalCPolyV_eq_zero_of_forall diffC hdiff0 d (by simp [diffC, hdM])
      have hgetD : diffC.getD d (0, 0) = lhsC.getD d (0, 0) - rhsC.getD d (0, 0) := by
        simp only [diffC, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hdM, Option.map_some, Option.getD_some]
      have hgetR : rhsC.getD d (0, 0) = (0, 0) := by
        have hnot : ¬(d < k + 2) := by omega
        simp only [rhsC, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hdM, Option.map_some, Option.getD_some, hnot, ↓reduceIte]
      have hgetL : lhsC.getD d (0, 0) = evalMpolyC Pd w := by
        simp only [lhsC, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hdM, Option.map_some, Option.getD_some]; rfl
      rw [hgetD, hgetR, hgetL] at hd0
      exact cComplex_eq_of_sub_zero hd0
    have hnil := mpoly_eval_zero_imp_nil n Pd rfl hPd_can hPd_zero
    have hmem : u ∈ Pd.terms := List.mem_filter.mpr ⟨hu, beq_self_eq_true _⟩
    rw [hnil] at hmem; cases hmem
  · omega

theorem mpoly_vieta_lt_zero (g : FmpzMpoly) (q : Nat → CComplex) (n k : Nat)
    (hk : k < n) (hnv : g.nvars = n) (hcan : mpolyIsCanonical g)
    (heval : ∀ v : Nat → CComplex, evalMpolyC g v =
      cSum (fun j => q (n - (k + 1) + j) * completeHomogEval v n (n - k) j) (k + 2)) :
    ∀ u ∈ g.terms, ∀ idx, idx < k → u.exp.getD idx 0 = 0 := by
  intro u hu idx hidx
  by_cases hpos : 0 < u.exp.getD idx 0
  · exfalso
    let d := u.exp.getD idx 0
    let M := g.terms.foldl (fun a t => max a (t.exp.getD idx 0 + 1)) 0
    have hM : ∀ t ∈ g.terms, t.exp.getD idx 0 < M := by
      have haux : ∀ (ts : List MpolyTerm) (acc : Nat),
          acc ≤ ts.foldl (fun a t => max a (t.exp.getD idx 0 + 1)) acc ∧
          ∀ t ∈ ts, t.exp.getD idx 0 < ts.foldl (fun a t => max a (t.exp.getD idx 0 + 1)) acc := by
        intro ts; induction ts with
        | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
        | cons a as iha =>
          intro acc; simp only [List.foldl_cons]
          obtain ⟨hle, hmem⟩ := iha (max acc (a.exp.getD idx 0 + 1))
          refine ⟨Nat.le_trans (Nat.le_max_left _ _) hle, fun t ht => ?_⟩
          rcases List.mem_cons.mp ht with rfl | hm
          · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_right _ _) hle)
          · exact hmem t hm
      exact (haux g.terms 0).2
    have hsplitMon : ∀ (w : Nat → CComplex) (x : CComplex) (e : List Nat), e.length = n →
        evalMonomialCAux (fun j => if j = idx then x else w j) 0 e =
          evalMonomialCAux (fun j => if j = idx then (1, 0) else w j) 0 e *
            caComplexPow x (e.getD idx 0) := by
      intro w x e he
      have hgen : ∀ (i : Nat) (es : List Nat),
          evalMonomialCAux (fun j => if j = idx then x else w j) i es =
          evalMonomialCAux (fun j => if j = idx then (1, 0) else w j) i es *
            (if i ≤ idx ∧ idx < i +
              es.length then caComplexPow x (es.getD (idx - i) 0) else (1, 0)) := by
        intro i es
        induction es generalizing i with
        | nil =>
          simp only [evalMonomialCAux, List.length_nil, Nat.add_zero]
          have hnot : ¬(i ≤ idx ∧ idx < i) := by omega
          simp only [hnot, ↓reduceIte]; change (1 : CComplex) = 1 * 1; grind
        | cons e0 rest ih =>
          simp only [evalMonomialCAux, List.length_cons]
          rw [ih (i + 1)]
          by_cases hie : i = idx
          · subst hie
            have hc1 : i ≤ i ∧ i < i + (rest.length + 1) := ⟨Nat.le_refl _, by omega⟩
            have hc2 : ¬(i + 1 ≤ i ∧ i < i + 1 + rest.length) := by omega
            simp only [↓reduceIte, hc1, hc2, Nat.sub_self, List.getD_cons_zero]
            have h1pow : caComplexPow (1, 0) e0 = (1, 0) := by
              induction e0 with
              | zero => rfl
              | succ e' ihe => simp only [caComplexPow, ihe]; change (1 : CComplex) * 1 = 1; grind
            rw [h1pow]; grind
          · simp only [hie, ↓reduceIte]
            by_cases hlt' : i + 1 ≤ idx ∧ idx < i + 1 + rest.length
            · have hc1 : i ≤ idx ∧ idx < i + (rest.length + 1) := by omega
              have hsub : idx - i = (idx - (i + 1)) + 1 := by omega
              simp only [hlt', hc1, hsub, List.getD_cons_succ, and_self, ↓reduceIte]; grind
            · have hc1 : ¬(i ≤ idx ∧ idx < i + (rest.length + 1)) := by omega
              simp only [hlt', hc1, ↓reduceIte]; grind
      have h0 := hgen 0 e
      have hc0 : 0 ≤ idx ∧ idx < 0 + e.length := by omega
      simp only [hc0, Nat.sub_zero] at h0; exact h0
    let Pd : FmpzMpoly := ⟨n, g.terms.filter (fun t => t.exp.getD idx 0 == d)⟩
    have hPd_can : mpolyIsCanonical Pd :=
      ⟨fun t ht => by
        have h1 := hcan.1 t (List.mem_filter.mp ht).1
        exact ⟨h1.1, by simp [Pd, h1.2, hnv]⟩,
       mpolyTermsSorted_filter _ hcan.2⟩
    have hPd_zero : ∀ w : Nat → CComplex, evalMpolyC Pd w = (0, 0) := by
      intro w
      let lhsC : List CComplex := (List.range M).map (fun j =>
        (g.terms.filter (fun t => t.exp.getD idx 0 == j)).foldl
          (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
            (evalMonomialCAux (fun l => if l = idx then (1, 0) else w l) 0 t.exp))) (0, 0))
      have hconst : ∀ x : CComplex, evalCPolyV lhsC x = evalCPolyV lhsC (0, 0) := by
        intro x
        have hL : ∀ y : CComplex,
          evalMpolyC g (fun l => if l = idx then y else w l) = evalCPolyV lhsC y :=
          fun y => evalMpolyC_group_key g.nvars g.terms (fun t => t.exp.getD idx 0)
            (fun l => if l = idx then y else w l) y
            (fun t => CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
              (evalMonomialCAux (fun l => if l = idx then (1, 0) else w l) 0 t.exp))
            M hM (fun t ht => by
              rw [hsplitMon w y t.exp (by rw [(hcan.1 t ht).2, hnv])]
              change CComplex.ofRat (t.coeff : Rat) * (_ * _) = CComplex.ofRat (t.coeff : Rat) * _ *
                _; grind)
        rw [← hL x, ← hL (0, 0), heval, heval]
        apply cSum_congr; intro j _
        rw [completeHomogEval_indep_lt (fun l => if l = idx then x else w l)
              (fun l => if l = idx then (0, 0) else w l) n (n - k) j (by omega)
              (fun l h1 _ => by
                have hne : ¬(l = idx) := by omega
                simp only [hne, ↓reduceIte])]
      let diffC : List CComplex := (List.range M).map (fun j =>
        if j = 0 then (0, 0) else lhsC.getD j (0, 0))
      have hdiff0 : ∀ x : CComplex, evalCPolyV diffC x = (0, 0) := by
        intro x
        have h0 : evalCPolyV lhsC (0, 0) = lhsC.getD 0 (0, 0) := by
          cases hL : lhsC with
          | nil => rfl
          | cons c0 cs => simp only [evalCPolyV, List.getD_cons_zero]; change c0 + 0 * _ = c0; grind
        have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) (hM u hu)
        let rhsC : List CComplex :=
          (List.range M).map (fun j => if j = 0 then lhsC.getD 0 (0, 0) else (0, 0))
        have hdiffEq : diffC =
          (List.range M).map (fun j => lhsC.getD j (0, 0) - rhsC.getD j (0, 0)) := by
          apply List.ext_getElem (by simp [diffC])
          intro j hj1 hj2
          have hjM : j < M := by simp [diffC] at hj1; exact hj1
          simp only [diffC, rhsC, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_range hjM, Option.map_some, Option.getD_some]
          by_cases hj0 : j = 0
          · subst hj0; simp only [↓reduceIte]; exact (cComplex_sub_self_zero _).symm
          · simp only [hj0, ↓reduceIte]; change _ = _ - 0; grind
        have hR : evalCPolyV rhsC x = lhsC.getD 0 (0, 0) := by
          rw [evalCPolyV_eq_cSum, List.length_map, List.length_range]
          rw [cSum_single _ (idx := 0) hMpos (fun j hj hne => by
            have hj0 : ¬(j = 0) := hne
            have hget : rhsC.getD j (0, 0) = (0, 0) := by
              simp only [rhsC, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range hj, Option.map_some, Option.getD_some, hj0, ↓reduceIte]
            rw [hget]; change (0 : CComplex) * _ = 0; grind)]
          have hget0 : rhsC.getD 0 (0, 0) = lhsC.getD 0 (0, 0) := by
            simp only [rhsC, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hMpos, Option.map_some, Option.getD_some, ↓reduceIte]
          rw [hget0]; change _ * 1 = _; grind
        rw [hdiffEq, evalCPolyV_sub_range lhsC rhsC M x (by simp [lhsC]) (by simp [rhsC]),
            hconst x, h0, hR]
        exact cComplex_sub_self_zero _
      have hdM : d < M := hM u hu
      have hd0 := evalCPolyV_eq_zero_of_forall diffC hdiff0 d (by simp [diffC, hdM])
      have hdNe : ¬(d = 0) := by omega
      have hgetD : diffC.getD d (0, 0) = lhsC.getD d (0, 0) := by
        simp only [diffC, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hdM, Option.map_some, Option.getD_some, hdNe, ↓reduceIte]
      rw [hgetD] at hd0
      have hmul : evalMpolyC Pd w = lhsC.getD d (0, 0) * caComplexPow (w idx) d := by
        have hgetL : lhsC.getD d (0, 0) = (g.terms.filter (fun t => t.exp.getD idx 0 == d)).foldl
            (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
              (evalMonomialCAux (fun l => if l = idx then (1, 0) else w l) 0 t.exp))) (0, 0) := by
          simp only [lhsC, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hdM, Option.map_some, Option.getD_some]
        rw [hgetL]
        have hfold_mul : ∀ (ts : List MpolyTerm),
            (∀ t ∈ ts, t.exp.getD idx 0 = d ∧ t.exp.length = n) →
            evalMpolyC ⟨n, ts⟩ w =
            ts.foldl (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
              (evalMonomialCAux (fun l => if l = idx then (1, 0) else w l) 0 t.exp))) (0, 0) *
              caComplexPow (w idx) d := by
          intro ts; induction ts with
          | nil => intro _; change (0 : CComplex) = 0 * _; grind
          | cons a as iha =>
            intro ha
            rw [evalMpolyC_cons, iha (fun t ht => ha t (List.mem_cons_of_mem _ ht))]
            obtain ⟨had, hal⟩ := ha a List.mem_cons_self
            have hwa : (fun l => if l = idx then w idx else w l) = w := by
              funext l; by_cases h : l = idx <;> simp [h]
            have hsp := hsplitMon w (w idx) a.exp hal
            rw [hwa, had] at hsp
            have hsh : ∀ (xs : List MpolyTerm) (init : CComplex),
                xs.foldl
                  (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
                  (evalMonomialCAux (fun l => if l = idx then (1, 0) else w l) 0 t.exp))) init =
                init +
                  xs.foldl
                    (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
                  (evalMonomialCAux (fun l => if l = idx then (1, 0) else w l) 0 t.exp))) (0, 0) :=
                    by
              intro xs; induction xs with
              | nil => intro init; change init = init + 0; grind
              | cons b bs ihb =>
                intro init; simp only [List.foldl_cons]
                rw [ihb, ihb (CComplex.cAdd (0, 0) _)]
                change (init + _) + _ = init + ((0 + _) + _); grind
            simp only [List.foldl_cons]
            rw [hsp, hsh as (CComplex.cAdd (0, 0) _)]
            have hring : ∀ (c1 c2 c3 c4 : CComplex),
                CComplex.cAdd (CComplex.cMul c1 (c2 * c3)) (c4 * c3) =
                (CComplex.cAdd (0, 0) (CComplex.cMul c1 c2) + c4) * c3 := fun c1 c2 c3 c4 => by
              change c1 * (c2 * c3) + c4 * c3 = ((0 + c1 * c2) + c4) * c3; grind
            exact hring _ _ _ _
        exact hfold_mul _ (fun t ht =>
          ⟨beq_iff_eq.mp (List.mem_filter.mp ht).2, by
              rw [(hcan.1 t (List.mem_filter.mp ht).1).2, hnv]⟩)
      rw [hmul, hd0]; change (0 : CComplex) * _ = 0; grind
    have hnil := mpoly_eval_zero_imp_nil n Pd rfl hPd_can hPd_zero
    have hmem : u ∈ Pd.terms := List.mem_filter.mpr ⟨hu, beq_self_eq_true _⟩
    rw [hnil] at hmem; cases hmem
  · omega

/-- **Vieta Generator Monicity Theorem**: any canonical `g : FmpzMpoly` with `g.nvars = n`
whose complex evaluation equals `∑_{j=0}^{k+1} q_{n-k-1+j} h_j(v_k, ..., v_{n-1})` (with `q n = 1`)
is monic (`∀ t, g.terms.head? = some t → t.coeff = 1`). -/
theorem mpoly_vieta_lead_one (g : FmpzMpoly) (q : Nat → CComplex) (n k : Nat)
    (hk : k < n) (hqn : q n = (1, 0)) (hnv : g.nvars = n) (hcan : mpolyIsCanonical g)
    (heval : ∀ v : Nat → CComplex, evalMpolyC g v =
      cSum (fun j => q (n - (k + 1) + j) * completeHomogEval v n (n - k) j) (k + 2)) :
    ∀ t, g.terms.head? = some t → t.coeff = 1 := by
  have hdegLe := mpoly_vieta_deg_le g q n k hnv hcan heval
  have hltZero := mpoly_vieta_lt_zero g q n k hk hnv hcan heval
  let unitK : MpolyExp := (List.range n).map (fun i => if i = k then k + 1 else 0)
  have hunitK_len : unitK.length = n := by simp [unitK]
  have hunitK_get : ∀ i, i < n → unitK.getD i 0 = if i = k then k + 1 else 0 := fun i hi => by
    simp [unitK, List.getD_eq_getElem?_getD, List.getElem?_range hi]
  have hexp_ge_sum : ∀ (e : List Nat) (idx : Nat),
    idx < e.length → e.getD idx 0 ≤ e.foldl (· + ·) 0 := by
    have hfold : ∀ (e : List Nat) (acc : Nat), e.foldl (· + ·) acc = acc + e.foldl (· + ·) 0 := by
      intro e; induction e with
      | nil => intro acc; simp
      | cons a as iha =>
        intro acc; simp only [List.foldl_cons, Nat.zero_add]; rw [iha (acc + a), iha a]; omega
    intro e; induction e with
    | nil => intro idx hi; simp at hi
    | cons a as iha =>
      intro idx hi
      simp only [List.foldl_cons, Nat.zero_add, hfold as a]
      cases idx with
      | zero => simp only [List.getD_cons_zero]; omega
      | succ idx' =>
        simp only [List.getD_cons_succ]
        have := iha idx' (by simp at hi; omega); omega
  have hexp_eq_unitK : ∀ (e : List Nat), e.length = n → e.foldl (· + ·) 0 ≤ k + 1 →
      e.getD k 0 = k + 1 → e = unitK := by
    intro e he hsum hek
    have hfold : ∀ (xs : List Nat) (acc : Nat), xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 :=
      by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons a as iha =>
        intro acc; simp only [List.foldl_cons, Nat.zero_add]; rw [iha (acc + a), iha a]; omega
    have hpair : ∀ (xs : List Nat) (i j : Nat), i < xs.length → j < xs.length → i ≠ j →
        xs.getD i 0 + xs.getD j 0 ≤ xs.foldl (· + ·) 0 := by
      intro xs; induction xs with
      | nil => intro i _ hi; simp at hi
      | cons a as iha =>
        intro i j hi hj hne
        simp only [List.foldl_cons, Nat.zero_add, hfold as a]
        cases i with
        | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ j' =>
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            have := hexp_ge_sum as j' (by simp at hj; omega); omega
        | succ i' =>
          cases j with
          | zero =>
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            have := hexp_ge_sum as i' (by simp at hi; omega); omega
          | succ j' =>
            simp only [List.getD_cons_succ]
            have := iha i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega); omega
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    have hgi : e[i]'hi1 = e.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
    have hgu : unitK[i]'hi2 = unitK.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    rw [hgi, hgu, hunitK_get i (by omega)]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte]; exact hek
    · simp only [hik, ↓reduceIte]
      have hp := hpair e i k (by omega) (by omega) hik
      omega
  have heval_v0 : ∀ (x : CComplex),
      evalMpolyC g (fun i => if i = k then x else (0, 0)) =
      evalCPolyV ((List.range (k + 2)).map (fun j => q (n - (k + 1) + j))) x := by
    intro x
    rw [heval, evalCPolyV_eq_cSum, List.length_map, List.length_range]
    apply cSum_congr; intro j hj
    rw [completeHomogEval_single x n k hk (n - k) j (Nat.le_refl _)]
    simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some]
  have hmon_v0 : ∀ (x : CComplex) (e : List Nat), e.length = n →
      evalMonomialCAux (fun i => if i = k then x else (0, 0)) 0 e =
        (if ∀ j, j < n → j ≠ k → e.getD j 0 = 0 then (1, 0) else (0, 0)) *
          caComplexPow x (e.getD k 0) := by
    intro x e he
    have hgen : ∀ (i : Nat) (es : List Nat),
        evalMonomialCAux (fun l => if l = k then x else (0, 0)) i es =
        (if ∀ j, j < es.length → i + j ≠ k → es.getD j 0 = 0 then (1, 0) else (0, 0)) *
          (if i ≤ k ∧ k < i + es.length then caComplexPow x (es.getD (k - i) 0) else (1, 0)) := by
      intro i es
      induction es generalizing i with
      | nil =>
        simp only [evalMonomialCAux, List.length_nil, Nat.add_zero]
        have h2 : ¬(i ≤ k ∧ k < i) := by omega
        simp only [h2, ↓reduceIte]
        have h1 : ∀ j, j < 0 → i + j ≠ k → [].getD j 0 = 0 := fun _ h =>
          absurd h (Nat.not_lt_zero _)
        split
        · change (1 : CComplex) = 1 * 1; grind
        · exact absurd h1 ‹_›
      | cons e0 rest ih =>
        simp only [evalMonomialCAux, List.length_cons]
        rw [ih (i + 1)]
        by_cases hik : i = k
        · subst hik
          have hc1 : i ≤ i ∧ i < i + (rest.length + 1) := ⟨Nat.le_refl _, by omega⟩
          have hc2 : ¬(i + 1 ≤ i ∧ i < i + 1 + rest.length) := by omega
          simp only [↓reduceIte, hc1, hc2, Nat.sub_self, List.getD_cons_zero]
          have hiff : (∀ j, j < rest.length + 1 → i + j ≠ i → (e0 :: rest).getD j 0 = 0) ↔
              (∀ j, j < rest.length → i + 1 + j ≠ i → rest.getD j 0 = 0) := by
            constructor
            · intro h j hj hne; exact h (j + 1) (by omega) (by omega)
            · intro h j hj hne
              cases j with
              | zero => exact absurd rfl hne
              | succ j' => exact h j' (by omega) (by omega)
          split
          · split
            · change caComplexPow x e0 * (1 * 1) = 1 * caComplexPow x e0; grind
            · exact absurd (hiff.mpr ‹_›) ‹_›
          · split
            · exact absurd (hiff.mp ‹_›) ‹_›
            · change caComplexPow x e0 * (0 * 1) = 0 * caComplexPow x e0; grind
        · simp only [hik, ↓reduceIte]
          cases e0 with
          | zero =>
            simp only [caComplexPow]
            have hiff : (∀ j, j < rest.length + 1 → i + j ≠ k → (0 :: rest).getD j 0 = 0) ↔
                (∀ j, j < rest.length → i + 1 + j ≠ k → rest.getD j 0 = 0) := by
              constructor
              · intro h j hj hne; exact h (j + 1) (by omega) (by omega)
              · intro h j hj hne
                cases j with
                | zero => rfl
                | succ j' => exact h j' (by omega) (by omega)
            by_cases hlt' : i + 1 ≤ k ∧ k < i + 1 + rest.length
            · have hc1 : i ≤ k ∧ k < i + (rest.length + 1) := by omega
              have hsub : k - i = (k - (i + 1)) + 1 := by omega
              simp only [hlt', hc1, hsub, List.getD_cons_succ, and_self, ↓reduceIte]
              split
              · split
                · change (1 : CComplex) * (1 * _) = 1 * _; grind
                · exact absurd (hiff.mpr ‹_›) ‹_›
              · split
                · exact absurd (hiff.mp ‹_›) ‹_›
                · change (1 : CComplex) * (0 * _) = 0 * _; grind
            · have hc1 : ¬(i ≤ k ∧ k < i + (rest.length + 1)) := by omega
              simp only [hlt', hc1, ↓reduceIte]
              split
              · split
                · change (1 : CComplex) * (1 * 1) = 1 * 1; grind
                · exact absurd (hiff.mpr ‹_›) ‹_›
              · split
                · exact absurd (hiff.mp ‹_›) ‹_›
                · change (1 : CComplex) * (0 * 1) = 0 * 1; grind
          | succ e0' =>
            have h0pow : caComplexPow (0, 0) (e0' + 1) = (0, 0) := by
              simp only [caComplexPow]; change CComplex.cMul _ (0, 0) = (0, 0)
              have hmul0 : ∀ z : CComplex, CComplex.cMul z (0, 0) = (0, 0) := fun z => by
                change z * 0 = 0; grind
              exact hmul0 _
            have hnot :
              ¬(∀ j, j < rest.length + 1 → i + j ≠ k → ((e0' + 1) :: rest).getD j 0 = 0) := by
              intro h; have := h 0 (Nat.succ_pos _) (by omega); simp at this
            rw [h0pow]
            have h0L : CComplex.cMul (0, 0)
              ((if ∀ j, j < rest.length → i + 1 + j ≠ k → rest.getD j 0 = 0
                then (1, 0) else (0, 0)) *
                if i + 1 ≤ k ∧ k < i + 1 +
                  rest.length then caComplexPow x (rest.getD (k - (i + 1)) 0) else (1, 0)) =
                (0, 0) := by change (0 : CComplex) * _ = 0; grind
            rw [h0L]; split
            · rename_i hgood; exact absurd hgood hnot
            · change (0 : CComplex) = 0 * _; grind
    have h0 := hgen 0 e
    rw [he, Nat.zero_add, Nat.sub_zero] at h0
    have hc0 : 0 ≤ k ∧ k < n := ⟨Nat.zero_le _, hk⟩
    have hif1 : (if 0 ≤ k ∧ k < n then caComplexPow x (e.getD k 0) else (1, 0)) =
        caComplexPow x (e.getD k 0) := by
      split
      · rfl
      · exact absurd hc0 ‹_›
    rw [hif1] at h0; rw [h0]
    split
    · rename_i h1; split
      · rfl
      · rename_i h2; exfalso; apply h2; intro j hj hne; exact h1 j hj (by omega)
    · rename_i h1; split
      · rename_i h2; exfalso; apply h1; intro j hj hne; exact h2 j hj (by omega)
      · rfl
  have hekLt : ∀ t ∈ g.terms, t.exp.getD k 0 < k + 2 := fun t ht => by
    have h1 := hexp_ge_sum t.exp k (by rw [(hcan.1 t ht).2, hnv]; exact hk)
    have h2 := hdegLe t ht; omega
  let lhsC : List CComplex := (List.range (k + 2)).map (fun d =>
    (g.terms.filter (fun t => t.exp.getD k 0 == d)).foldl
      (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
        (if ∀ j, j < n → j ≠ k → t.exp.getD j 0 = 0 then (1, 0) else (0, 0)))) (0, 0))
  let rhsC : List CComplex := (List.range (k + 2)).map (fun j => q (n - (k + 1) + j))
  let diffC : List CComplex :=
    (List.range (k + 2)).map (fun j => lhsC.getD j (0, 0) - rhsC.getD j (0, 0))
  have hdiff0 : ∀ x : CComplex, evalCPolyV diffC x = (0, 0) := by
    intro x
    have hL := evalMpolyC_group_key g.nvars g.terms (fun t => t.exp.getD k 0)
      (fun i => if i = k then x else (0, 0)) x
      (fun t => CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
        (if ∀ j, j < n → j ≠ k → t.exp.getD j 0 = 0 then (1, 0) else (0, 0)))
      (k + 2) hekLt (fun t ht => by
        rw [hmon_v0 x t.exp (by rw [(hcan.1 t ht).2, hnv])]
        change CComplex.ofRat (t.coeff : Rat) * (_ * _) = CComplex.ofRat (t.coeff : Rat) * _ *
          _; grind)
    rw [evalCPolyV_sub_range lhsC rhsC (k + 2) x (by simp [lhsC]) (by simp [rhsC]),
        ← hL, heval_v0 x]
    exact cComplex_sub_self_zero _
  have htop0 := evalCPolyV_eq_zero_of_forall diffC hdiff0 (k + 1) (by simp [diffC])
  have hgetD : diffC.getD (k + 1) (0, 0) = lhsC.getD (k + 1) (0, 0) - rhsC.getD (k + 1) (0, 0) := by
    simp only [diffC, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_self (k + 1)), Option.map_some, Option.getD_some]
  have hgetR : rhsC.getD (k + 1) (0, 0) = (1, 0) := by
    simp only [rhsC, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_self (k + 1)), Option.map_some, Option.getD_some]
    rw [show n - (k + 1) + (k + 1) = n by omega, hqn]
  have hgetL : lhsC.getD (k + 1) (0, 0) = (1, 0) := by
    rw [hgetD, hgetR] at htop0
    exact cComplex_eq_of_sub_zero htop0
  have hfil_mem : ∀ u ∈ g.terms.filter (fun t => t.exp.getD k 0 == k + 1), u.exp = unitK :=
    fun u hu => by
    have hup := (List.mem_filter.mp hu).1
    exact hexp_eq_unitK u.exp (by rw [(hcan.1 u hup).2, hnv]) (hdegLe u hup)
      (beq_iff_eq.mp (List.mem_filter.mp hu).2)
  have hLval : lhsC.getD (k + 1) (0, 0) =
      (g.terms.filter (fun t => t.exp.getD k 0 == k + 1)).foldl
        (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
          (if ∀ j, j < n → j ≠ k → t.exp.getD j 0 = 0 then (1, 0) else (0, 0)))) (0, 0) := by
    simp only [lhsC, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_self (k + 1)), Option.map_some, Option.getD_some]
  have hfil_nonnil : g.terms.filter (fun t => t.exp.getD k 0 == k + 1) ≠ [] := by
    intro hnil
    rw [hLval, hnil] at hgetL
    have h1 : CReal.ofRat 0 = CReal.ofRat 1 := by
      rw [CReal.ofRat_zero, CReal.ofRat_one]; exact congrArg Prod.fst hgetL
    have h2 : (0 : Rat) = 1 := CReal.ofRat_inj.mp h1
    exact absurd h2 (by decide)
  cases hfil : g.terms.filter (fun t => t.exp.getD k 0 == k + 1) with
  | nil => exact absurd hfil hfil_nonnil
  | cons tTop restTop =>
    have hrestNil : restTop = [] := by
      cases restTop with
      | nil => rfl
      | cons t2 _ =>
        have hs := mpolyTermsSorted_filter (fun t => t.exp.getD k 0 == k + 1) hcan.2
        rw [hfil] at hs
        have h1 := hfil_mem tTop (by rw [hfil]; exact List.mem_cons_self)
        have h2 := hfil_mem t2 (by rw [hfil]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [mpolyTermsSorted, h1, h2] at hs
        exact absurd hs.1 (mpolyExpCmp_irrefl unitK)
    subst hrestNil
    have htTop_exp : tTop.exp = unitK := hfil_mem tTop (by rw [hfil]; exact List.mem_cons_self)
    have htTop_coeff : tTop.coeff = 1 := by
      rw [hLval, hfil] at hgetL
      simp only [List.foldl_cons, List.foldl_nil] at hgetL
      have hall0 : ∀ j, j < n → j ≠ k → tTop.exp.getD j 0 = 0 := fun j hj hne => by
        rw [htTop_exp, hunitK_get j hj]; simp only [hne, ↓reduceIte]
      split at hgetL
      · have hL1 : CComplex.ofRat (tTop.coeff : Rat) = (1, 0) := by
          have hz : ∀ x : CComplex, CComplex.cAdd (0, 0) (CComplex.cMul x (1, 0)) = x := fun x => by
            change (0 : CComplex) + x * 1 = x; grind
          rwa [hz] at hgetL
        have h1 : CReal.ofRat (tTop.coeff : Rat) = CReal.ofRat 1 := by
          rw [CReal.ofRat_one]; exact congrArg Prod.fst hL1
        have h2 : (tTop.coeff : Rat) = 1 := CReal.ofRat_inj.mp h1
        have := congrArg Rat.num h2; simpa using this
      · exact absurd hall0 ‹_›
    have htTop_mem : tTop ∈ g.terms :=
      (List.mem_filter.mp (by rw [hfil]; exact List.mem_cons_self)).1
    intro t hd
    cases hts : g.terms with
    | nil => rw [hts] at htTop_mem; cases htTop_mem
    | cons t0 rest =>
      rw [hts] at hd; simp only [List.head?_cons, Option.some.injEq] at hd; subst hd
      rw [hts] at htTop_mem
      rcases List.mem_cons.mp htTop_mem with rfl | hmem
      · exact htTop_coeff
      · exfalso
        have hgt := mpolyTermsSorted_head_gtC (by rw [← hts]; exact hcan.2) tTop hmem
        rw [htTop_exp] at hgt
        have hcmp : ∀ (a b : List Nat) (i : Nat), a.length = b.length →
            (∀ j, j < a.length → i + j < k → a.getD j 0 = 0 ∧ b.getD j 0 = 0) →
            (i ≤ k → k < i + a.length → a.getD (k - i) 0 ≤ b.getD (k - i) 0 ∧
              (a.getD (k - i) 0 = b.getD (k - i) 0 → a = b)) →
            (k < i → False) → mpolyExpCmp a b ≠ .gt := by
          intro a; induction a with
          | nil => intro b _ hlen _ _ _; cases b with | nil => simp [mpolyExpCmp] | cons _ _ =>
                                           simp at hlen
          | cons a0 as iha =>
            intro b i hlen hlt hge hkn
            cases b with
            | nil => simp at hlen
            | cons b0 bs =>
              by_cases hik : i < k
              · obtain ⟨ha0, hb0⟩ := hlt 0 (Nat.succ_pos _) (by omega)
                simp only [List.getD_cons_zero] at ha0 hb0
                simp only [mpolyExpCmp, ha0, hb0, Nat.lt_irrefl, ↓reduceIte]
                exact iha bs (i + 1) (by simp at hlen; omega)
                  (fun j hj hlt' => hlt (j + 1) (by simp at hj ⊢; omega) (by omega))
                  (fun h1 h2 => by
                    have hsub : k - i = (k - (i + 1)) + 1 := by omega
                    obtain ⟨hle, heq⟩ := hge (by omega) (by simp at h2 ⊢; omega)
                    rw [hsub] at hle heq
                    simp only [List.getD_cons_succ] at hle heq
                    exact ⟨hle, fun h => by have := heq h; cases this; rfl⟩)
                  (by omega)
              · have hieq : i = k := by
                  by_cases hki : k < i
                  · exact absurd hki hkn
                  · omega
                subst hieq
                obtain ⟨hle, heq⟩ := hge (Nat.le_refl _) (by simp)
                simp only [Nat.sub_self, List.getD_cons_zero] at hle heq
                simp only [mpolyExpCmp]
                by_cases hlt' : a0 < b0
                · simp [hlt']
                · have hab : a0 = b0 := by omega
                  have hfull := heq hab
                  cases hfull
                  simp only [Nat.lt_irrefl, ↓reduceIte]
                  exact mpolyExpCmp_irrefl as
        have ht0_mem : t0 ∈ g.terms := by rw [hts]; exact List.mem_cons_self
        exact hcmp t0.exp unitK 0 (by rw [(hcan.1 t0 ht0_mem).2, hnv, hunitK_len])
          (fun j hj hjk => ⟨hltZero t0 ht0_mem j (by omega), by
            rw [hunitK_get j (by rw [(hcan.1 t0 ht0_mem).2, hnv] at hj; omega)]
            have hne : ¬(j = k) := by omega
            simp only [hne, ↓reduceIte]⟩)
          (fun _ _ => by
            rw [Nat.sub_zero, hunitK_get k hk]
            simp only [↓reduceIte]
            refine ⟨by have := hekLt t0 ht0_mem; omega, fun heq =>
              hexp_eq_unitK t0.exp (by rw [(hcan.1 t0 ht0_mem).2, hnv]) (hdegLe t0 ht0_mem) heq⟩)
          (by omega) hgt


end

end LeanQbe.T.Examples.Flint.Proofs
