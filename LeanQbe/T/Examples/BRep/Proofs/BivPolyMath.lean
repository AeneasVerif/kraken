/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.BRep.Ref.BivPoly
public import LeanQbe.T.Examples.BRep.Spec.BivPoly
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyResMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
import LeanQbe.T.Examples.Flint.Proofs.MatrixCharpolyMath
import LeanQbe.T.Examples.Flint.Proofs.QqbarMath
import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Bivariate Polynomial Algebra & Collins–Brown Subresultant Soundness
  (`BRep/Proofs/BivPolyMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `#assert_std3`) algebraic foundations for all `12` functions
in `BRep/Src/BivPoly.lean`:
1. `evalZPolyCReal` / `crealPow` / `evalBivZPolyCReal` ring & evaluation homomorphisms.
2. `bivIsNormal`, `bivNormalise`, `bivDerivT`, `bivMaxDegS` structural characterizations.
3. Exact rational specialization identities (`eval_t_rat` and `eval_s_rat` Horner invariant).
4. Pseudo-remainder algebraic step invariants (`bivPseudoRem_step_*`).
5. **Exact Collins–Brown Subresultant Projection Theorem (`biv_subres_vanishes_at_common_root`):**
   connects `brep_biv_subresultant_res_t` via `FmpzPolyResMath.subresultant_step_inv`,
   `MatrixCharpolyMath.detPoly_evalC`, `RealAlgebra.evalRealPoly_eq_zero_of_too_many_roots`,
   and `MatrixCharpolyMath.detC_eq_zero_of_mulVec_eq_zero` to unconditionally prove that any
   common root `(s, t) ∈ CReal × CReal` of `F, G` (not both `t`-degree `0`) satisfies `Res(s) = 0`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 0. Private Range & Utility Helpers -/

private theorem biv_polyMapRangeAux_length {α : Type} (f : Nat → α) (s n : Nat) :
    (polyMapRangeAux f s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih => simp [polyMapRangeAux, ih]

private theorem biv_polyMapRange_length {α : Type} (n : Nat) (f : Nat → α) :
    (polyMapRange n f).length = n := biv_polyMapRangeAux_length f 0 n

private theorem biv_polyMapRangeAux_getElem {α : Type} (f : Nat → α) (s n i : Nat)
    (hi : i < (polyMapRangeAux f s n).length) :
    (polyMapRangeAux f s n)[i]'hi = f (s + i) := by
  induction n generalizing s i with
  | zero => simp [polyMapRangeAux] at hi
  | succ k ih =>
    cases i with
    | zero => simp [polyMapRangeAux]
    | succ j =>
      simp only [polyMapRangeAux, List.getElem_cons_succ]
      rw [ih (s + 1) j (by simp [polyMapRangeAux] at hi; exact hi)]
      congr 1; omega

private theorem biv_polyMapRange_getElem {α : Type} (n : Nat) (f : Nat → α) (i : Nat)
    (hi : i < (polyMapRange n f).length) :
    (polyMapRange n f)[i]'hi = f i := by
  unfold polyMapRange
  simpa using biv_polyMapRangeAux_getElem f 0 n i hi

private theorem biv_mem_polyMapRange {α : Type} (n : Nat) (f : Nat → α) {y : α}
    (hy : y ∈ polyMapRange n f) : ∃ i : Nat, i < n ∧ f i = y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  refine ⟨i, by rwa [biv_polyMapRange_length] at hi, (biv_polyMapRange_getElem n f i hi).symm⟩

private theorem biv_pairwiseNe_natRangeAux (s n : Nat) :
    PairwiseNe (polyMapRangeAux (fun j => CReal.ofRat ((j + 1 : Nat) : Rat)) s n) := by
  induction n generalizing s with
  | zero => trivial
  | succ k ih =>
    refine ⟨fun y hy => ?_, ih (s + 1)⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [biv_polyMapRangeAux_getElem]
    intro heq
    have hq : ((s + 1 : Nat) : Rat) = ((s + 1 + i + 1 : Nat) : Rat) := by
      have h1 := CReal.ofRat_inj.mp heq
      simpa [Nat.add_assoc] using h1
    have hlt : ((s + 1 : Nat) : Rat) < ((s + 1 + i + 1 : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (by omega)
    exact Rat.ne_of_lt hlt hq

private theorem biv_pairwiseNe_natRange (n : Nat) :
    PairwiseNe (polyMapRange n fun j => CReal.ofRat ((j + 1 : Nat) : Rat)) :=
  biv_pairwiseNe_natRangeAux 0 n

private theorem biv_evalRealPoly_eq_zero_of_all_zero {p : List CReal} (h : ∀ c ∈ p, c = 0)
    (x : CReal) : evalRealPoly p x = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [evalRealPoly, h a (by simp), ih (fun c hc => h c (by simp [hc])),
      CReal.mul_zero, CReal.add_zero]

private theorem biv_qPolyMul_eq_zero_iff (a b : FmpqPoly) :
    qPolyMul a b = [] ↔ qPolyNormalise a = [] ∨ qPolyNormalise b = [] := by
  constructor
  · intro h0
    by_cases ha : qPolyNormalise a = []
    · exact Or.inl ha
    · by_cases hb : qPolyNormalise b = []
      · exact Or.inr hb
      · exfalso
        have hlen :=
          qPolyMul_length_eq (qPolyIsNormal_normalise a) (qPolyIsNormal_normalise b) ha hb
        have heq : qPolyMul (qPolyNormalise a) (qPolyNormalise b) = qPolyMul a b := by
          apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
          intro z
          rw [evalQPolyComplex_mul, evalQPolyComplex_mul,
            evalQPolyComplex_normalise, evalQPolyComplex_normalise]
        rw [heq, h0] at hlen
        have ha1 : 1 ≤ (qPolyNormalise a).length := by
          cases h : qPolyNormalise a with | nil => exact absurd h ha | cons _ _ => simp
        have hb1 : 1 ≤ (qPolyNormalise b).length := by
          cases h : qPolyNormalise b with | nil => exact absurd h hb | cons _ _ => simp
        simp at hlen; omega
  · rintro (ha | hb)
    · apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul a b) qPolyIsNormal_nil
      intro z
      rw [evalQPolyComplex_mul, ← evalQPolyComplex_normalise a, ha, evalQPolyComplex_nil]
      change (0 : CComplex) * _ = 0; grind
    · apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul a b) qPolyIsNormal_nil
      intro z
      rw [evalQPolyComplex_mul, ← evalQPolyComplex_normalise b, hb, evalQPolyComplex_nil]
      change _ * (0 : CComplex) = 0; grind

private theorem bv_and_and_one_ne_zero (a b : Nat) :
    (((BitVec.ofNat 64 a &&& BitVec.ofNat 64 b) &&& 1#64) ≠ 0#64) ↔ (a * b) % 2 ≠ 0 := by
  have hto : ((BitVec.ofNat 64 a &&& BitVec.ofNat 64 b) &&& 1#64).toNat = (a % 2) * (b % 2) := by
    rw [BitVec.toNat_and, BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 by decide,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hm1 : ((a % 2 ^ 64 &&& b % 2 ^ 64) &&& 1) = (a % 2) &&& (b % 2) := by
      have ha : ∀ x : Nat, (x % 2 ^ 64) % 2 = x % 2 := fun x => by omega
      have hb : ∀ x : Nat, x &&& 1 = x % 2 := fun x => Nat.and_one_is_mod x
      have hc : ∀ x y : Nat, (x &&& y) &&& 1 = (x &&& 1) &&& (y &&& 1) := fun x y => by
        apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
        cases i with
        | zero => simp
        | succ k =>
          have h1 : (1 : Nat).testBit (k + 1) = false := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have hpow : 1 < 2 ^ (k + 1) := by
              calc 1 < 2 ^ 1 := by decide
                _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos k)
            rw [Nat.div_eq_of_lt hpow]
            rfl
          simp [h1]
      rw [hc, hb, hb, ha, ha]
    rw [hm1]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb]
  have hne0 : ((BitVec.ofNat 64 a &&& BitVec.ofNat 64 b) &&& 1#64) ≠ 0#64 ↔
      ((BitVec.ofNat 64 a &&& BitVec.ofNat 64 b) &&& 1#64).toNat ≠ 0 := by
    constructor
    · intro hne h0; apply hne; apply BitVec.eq_of_toNat_eq; simpa using h0
    · intro hne h0; apply hne; rw [h0]; rfl
  rw [hne0, hto, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [ha, hb]

/-! ## 1. `evalZPolyCReal`, `crealPow`, & `evalBivZPolyCReal` Laws -/

private theorem evalZPolyCReal_eq_real (P : FmpzPoly) (x : CReal) :
    evalZPolyCReal P x = evalZPolyReal P x := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalZPolyCReal, evalZPolyReal, ih]
    rfl

private theorem evalZPolyComplex_ofReal_fst (P : FmpzPoly) (x : CReal) :
    (evalZPolyComplex P (CComplex.ofReal x)).1 = evalZPolyCReal P x := by
  rw [evalZPolyComplex_ofReal, evalZPolyCReal_eq_real]
  rfl

public theorem evalZPolyCReal_nil (x : CReal) : evalZPolyCReal [] x = (0 : CReal) := rfl

public theorem evalZPolyCReal_one (x : CReal) : evalZPolyCReal zPolyOne x = (1 : CReal) := by
  rw [← evalZPolyComplex_ofReal_fst, evalZPolyComplex_one]; rfl

public theorem evalZPolyCReal_singleton (c : Int) (x : CReal) :
    evalZPolyCReal [c] x = CReal.ofRat (Rat.ofInt c) := by
  simp only [evalZPolyCReal]; grind

public theorem evalZPolyCReal_normalise (P : FmpzPoly) (x : CReal) :
    evalZPolyCReal (zPolyNormalise P) x = evalZPolyCReal P x := by
  rw [← evalZPolyComplex_ofReal_fst, ← evalZPolyComplex_ofReal_fst, evalZPolyComplex_normalise]

public theorem evalZPolyCReal_neg (P : FmpzPoly) (x : CReal) :
    evalZPolyCReal (zPolyNeg P) x = -evalZPolyCReal P x := by
  rw [← evalZPolyComplex_ofReal_fst, ← evalZPolyComplex_ofReal_fst, evalZPolyComplex_neg]; rfl

public theorem evalZPolyCReal_add (A B : FmpzPoly) (x : CReal) :
    evalZPolyCReal (zPolyAdd A B) x = evalZPolyCReal A x + evalZPolyCReal B x := by
  rw [← evalZPolyComplex_ofReal_fst, ← evalZPolyComplex_ofReal_fst, ← evalZPolyComplex_ofReal_fst,
    evalZPolyComplex_add]; rfl

public theorem evalZPolyCReal_sub (A B : FmpzPoly) (x : CReal) :
    evalZPolyCReal (zPolySub A B) x = evalZPolyCReal A x - evalZPolyCReal B x := by
  rw [← evalZPolyComplex_ofReal_fst, ← evalZPolyComplex_ofReal_fst, ← evalZPolyComplex_ofReal_fst,
    evalZPolyComplex_sub]; rfl

public theorem evalZPolyCReal_scale (c : Int) (P : FmpzPoly) (x : CReal) :
    evalZPolyCReal (zPolyScale c P) x = CReal.ofRat (Rat.ofInt c) * evalZPolyCReal P x := by
  rw [← evalZPolyComplex_ofReal_fst, evalZPolyComplex_scale, evalZPolyComplex_ofReal]
  change (CComplex.cMul (CReal.ofRat (c : Rat), (0 : CReal)) (evalZPolyReal P x, (0 : CReal))).1 = _
  unfold CComplex.cMul
  rw [evalZPolyCReal_eq_real]
  have hcast : (c : Rat) = Rat.ofInt c := rfl
  rw [hcast]; grind

public theorem evalZPolyCReal_mul (A B : FmpzPoly) (x : CReal) :
    evalZPolyCReal (zPolyMul A B) x = evalZPolyCReal A x * evalZPolyCReal B x := by
  rw [← evalZPolyComplex_ofReal_fst, evalZPolyComplex_mul,
    evalZPolyComplex_ofReal, evalZPolyComplex_ofReal]
  change (CComplex.cMul (evalZPolyReal A x, (0 : CReal)) (evalZPolyReal B x, (0 : CReal))).1 = _
  unfold CComplex.cMul
  rw [evalZPolyCReal_eq_real, evalZPolyCReal_eq_real]; grind

public theorem evalZPolyCReal_int (P : FmpzPoly) (n : Int) :
    evalZPolyCReal P (CReal.ofRat (Rat.ofInt n)) = CReal.ofRat (Rat.ofInt (evalZPolyInt P n)) := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalZPolyCReal, evalZPolyInt, ih]
    rw [← CReal.ofRat_mul, ← CReal.ofRat_add]
    congr 1
    have h1 : Rat.ofInt (c + n * evalZPolyInt cs n) =
        Rat.ofInt c + Rat.ofInt n * Rat.ofInt (evalZPolyInt cs n) := by
      change ((c + n * evalZPolyInt cs n : Int) : Rat) =
        (c : Rat) + (n : Rat) * (evalZPolyInt cs n : Rat)
      rw [Rat.intCast_add, Rat.intCast_mul]
    exact h1.symm

public theorem crealPow_zero (x : CReal) : crealPow x 0 = (1 : CReal) := rfl

public theorem crealPow_succ (x : CReal) (n : Nat) : crealPow x (n + 1) = x * crealPow x n := rfl

public theorem crealPow_add (x : CReal) (a b : Nat) :
    crealPow x (a + b) = crealPow x a * crealPow x b := by
  induction a with
  | zero => simp only [Nat.zero_add, crealPow]; grind
  | succ k ih => rw [Nat.succ_add, crealPow, crealPow, ih]; grind

public theorem crealPow_mul (x y : CReal) (n : Nat) :
    crealPow (x * y) n = crealPow x n * crealPow y n := by
  induction n with
  | zero => simp only [crealPow]; grind
  | succ k ih => simp only [crealPow, ih]; grind

public theorem crealPow_ofRat_int (z : Int) (n : Nat) :
    crealPow (CReal.ofRat (Rat.ofInt z)) n = CReal.ofRat (Rat.ofInt (polyIntPow z n)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [crealPow, polyIntPow, ih, ← CReal.ofRat_mul]
    congr 1
    change (z : Rat) * (polyIntPow z k : Rat) = ((z * polyIntPow z k : Int) : Rat)
    rw [Rat.intCast_mul]

public theorem crealPow_zero_pos {n : Nat} (hn : 0 < n) : crealPow (0 : CReal) n = (0 : CReal) := by
  cases n with
  | zero => omega
  | succ k => simp only [crealPow]; grind

public theorem evalBivZPolyCReal_nil (s t : CReal) :
    evalBivZPolyCReal [] s t = (0 : CReal) := rfl

public theorem evalBivZPolyCReal_append (A B : BivZPoly) (s t : CReal) :
    evalBivZPolyCReal (A ++ B) s t =
      evalBivZPolyCReal A s t + crealPow t A.length * evalBivZPolyCReal B s t := by
  induction A with
  | nil => simp only [List.nil_append, List.length_nil, evalBivZPolyCReal, crealPow]; grind
  | cons c cs ih =>
    simp only [List.cons_append, List.length_cons, evalBivZPolyCReal, crealPow, ih]
    grind

public theorem evalBivZPolyCReal_snoc (A : BivZPoly) (c : FmpzPoly) (s t : CReal) :
    evalBivZPolyCReal (A ++ [c]) s t =
      evalBivZPolyCReal A s t + crealPow t A.length * evalZPolyCReal c s := by
  rw [evalBivZPolyCReal_append]
  simp only [evalBivZPolyCReal]; grind

public theorem evalBivZPolyCReal_scale_s (C : FmpzPoly) (F : BivZPoly) (s t : CReal) :
    evalBivZPolyCReal (F.map fun c => zPolyMul c C) s t =
      evalZPolyCReal C s * evalBivZPolyCReal F s t := by
  induction F with
  | nil => simp only [List.map_nil, evalBivZPolyCReal]; grind
  | cons c cs ih =>
    simp only [List.map_cons, evalBivZPolyCReal, evalZPolyCReal_mul, ih]
    grind

public theorem evalBivZPolyCReal_eq_zero_of_all_zero {F : BivZPoly} {s t : CReal}
    (h : ∀ c ∈ F, evalZPolyCReal c s = (0 : CReal)) :
    evalBivZPolyCReal F s t = (0 : CReal) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalBivZPolyCReal, h c (by simp), ih (fun x hx => h x (by simp [hx]))]
    grind

/-! ## 2. `bivIsNormal`, `bivNormalise`, `bivDerivT`, & `bivMaxDegS` -/

public theorem bivIsNormal_nil : bivIsNormal [] := by
  exact ⟨fun _ hc => absurd hc (by simp), trivial⟩

public theorem bivNormalise_nil : bivNormalise [] = [] := rfl

public theorem bivIsNormal_of_take_last {F : BivZPoly}
    (hAll : ∀ c ∈ F, zPolyIsNormal c)
    (hLast : F = [] ∨ F.getD (F.length - 1) [] ≠ []) : bivIsNormal F := by
  refine ⟨hAll, ?_⟩
  cases hr : F.reverse with
  | nil => trivial
  | cons c cs =>
    rcases hLast with rfl | hne
    · simp at hr
    · have hlen : 0 < F.length := by
        cases F with | nil => simp at hr | cons _ _ => simp
      have h1 : F.reverse[0]'(by rw [hr]; simp) = c := by simp [hr]
      rw [List.getElem_reverse] at h1
      simp only [Nat.sub_zero] at h1
      rw [list_getD_lt (by omega), h1] at hne
      exact hne

public theorem bivIsNormal_last_ne_nil {F : BivZPoly} (hN : bivIsNormal F) (hne : F ≠ []) :
    F.getD (F.length - 1) [] ≠ [] := by
  rcases hN with ⟨_, hrev⟩
  cases hr : F.reverse with
  | nil =>
    have := congrArg List.reverse hr
    simp at this
    exact absurd this hne
  | cons c cs =>
    rw [hr] at hrev
    have hlen : 0 < F.length := by
      cases F with | nil => exact absurd rfl hne | cons _ _ => simp
    have h1 : F.reverse[0]'(by rw [hr]; simp) = c := by simp [hr]
    rw [List.getElem_reverse] at h1
    simp only [Nat.sub_zero] at h1
    rw [list_getD_lt (by omega), h1]
    exact hrev

public theorem bivNormalise_of_take_zero {F : BivZPoly} {k : Nat}
    (hk : k ≤ F.length)
    (hdrop : ∀ i, k ≤ i → i < F.length → F.getD i [] = [])
    (hlast : k = 0 ∨ F.getD (k - 1) [] ≠ []) :
    bivNormalise F = F.take k := by
  unfold bivNormalise
  have hrev : F.reverse = (F.drop k).reverse ++ (F.take k).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  rw [hrev]
  have hdropAll : ∀ c ∈ (F.drop k).reverse, c.isEmpty = true := by
    intro c hc
    rw [List.mem_reverse] at hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hlen : (F.drop k).length = F.length - k := List.length_drop
    have h1 : (F.drop k)[j]'hj = F[k + j]'(by omega) := List.getElem_drop
    rw [h1, ← list_getD_lt (d := []) (by omega), hdrop (k + j) (by omega) (by omega)]
    rfl
  have hdwApp : ∀ (xs ys : BivZPoly), (∀ c ∈ xs, c.isEmpty = true) →
      (xs ++ ys).dropWhile (fun c => c.isEmpty) = ys.dropWhile (fun c => c.isEmpty) := by
    intro xs ys hall
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.cons_append, List.dropWhile_cons, hall x (by simp), ↓reduceIte]
      exact ih (fun c hc => hall c (by simp [hc]))
  rw [hdwApp _ _ hdropAll]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hne : F.getD (k - 1) [] ≠ [] := hlast.resolve_left hk0
    cases htk : (F.take k).reverse with
    | nil =>
      have hlen0 := congrArg List.length htk
      simp only [List.length_reverse, List.length_take_of_le hk, List.length_nil] at hlen0
      exact absurd hlen0 hk0
    | cons c cs =>
      have hkpos : 0 < k := by omega
      have hlen : (F.take k).length = k := List.length_take_of_le hk
      have hc0 : (F.take k).reverse[0]'(by rw [htk]; simp) = c := by simp [htk]
      rw [List.getElem_reverse] at hc0
      have hget : F.getD (k - 1) [] = c := by
        rw [list_getD_lt (by omega)]
        have h1 : (F.take k)[(F.take k).length - 1 - 0]'(by omega) = F[k - 1]'(by omega) := by
          simp only [hlen, Nat.sub_zero, List.getElem_take]
        rw [← h1, hc0]
      have hcne : c ≠ [] := hget ▸ hne
      have hce : c.isEmpty = false := by
        cases c with | nil => exact absurd rfl hcne | cons _ _ => rfl
      simp only [List.dropWhile_cons, hce, Bool.false_eq_true, ↓reduceIte]
      rw [← htk, List.reverse_reverse]

public theorem bivNormalise_isNormal {F : BivZPoly} (hAll : ∀ c ∈ F, zPolyIsNormal c) :
    bivIsNormal (bivNormalise F) := by
  unfold bivNormalise bivIsNormal
  constructor
  · intro c hc
    rw [List.mem_reverse] at hc
    have hc1 := (List.dropWhile_sublist (l := F.reverse) (p := fun c => c.isEmpty)).subset hc
    rw [List.mem_reverse] at hc1
    exact hAll c hc1
  · rw [List.reverse_reverse]
    cases hd : F.reverse.dropWhile (fun c => c.isEmpty) with
    | nil => trivial
    | cons c cs =>
      have hnot := List.head_dropWhile_not (l := F.reverse) (p := fun x : FmpzPoly => x.isEmpty)
      cases c with
      | nil =>
        have hne : (F.reverse.dropWhile fun x => x.isEmpty) ≠ [] := by rw [hd]; simp
        have h1 := hnot hne
        simp [hd] at h1
      | cons _ _ => simp

public theorem bivNormalise_idemp_of_isNormal {F : BivZPoly} (hN : bivIsNormal F) :
    bivNormalise F = F := by
  have h := bivNormalise_of_take_zero (F := F) (k := F.length) (Nat.le_refl F.length)
    (fun _ h1 h2 => by omega)
    (by
      by_cases h0 : F.length = 0
      · exact Or.inl h0
      · exact Or.inr (bivIsNormal_last_ne_nil hN (fun hn => h0 (by simp [hn]))))
  simpa using h

public theorem bivNormalise_length_le (F : BivZPoly) : (bivNormalise F).length ≤ F.length := by
  unfold bivNormalise
  rw [List.length_reverse]
  have h1 : (F.reverse.dropWhile fun c => c.isEmpty).length ≤ F.reverse.length :=
    List.Sublist.length_le (List.dropWhile_sublist _)
  simpa using h1

public theorem bivNormalise_length_lt_of_last_nil {F : BivZPoly} (hpos : 0 < F.length)
    (hlast : F.getD (F.length - 1) [] = []) :
    (bivNormalise F).length < F.length := by
  unfold bivNormalise
  rw [List.length_reverse]
  cases hr : F.reverse with
  | nil =>
    have hlen0 := congrArg List.length hr
    simp only [List.length_reverse, List.length_nil] at hlen0
    omega
  | cons c cs =>
    have h1 : F.reverse[0]'(by rw [hr]; simp) = c := by simp [hr]
    rw [List.getElem_reverse] at h1
    have hc : c = [] := by
      have h2 := hlast; rw [list_getD_lt (by omega)] at h2
      have h3 : F[F.length - 1 - 0]'(by omega) = F[F.length - 1]'(by omega) := rfl
      rw [← h1, h3, h2]
    subst hc
    simp only [List.dropWhile_cons, List.isEmpty_nil, ↓reduceIte]
    have hsub := List.Sublist.length_le (List.dropWhile_sublist (l := cs) (p := fun c => c.isEmpty))
    have hlen : cs.length + 1 = F.length := by
      have := congrArg List.length hr
      simp only [List.length_reverse, List.length_cons] at this; omega
    omega

public theorem evalBivZPolyCReal_normalise (F : BivZPoly) (s t : CReal) :
    evalBivZPolyCReal (bivNormalise F) s t = evalBivZPolyCReal F s t := by
  unfold bivNormalise
  have haux : ∀ (xs : BivZPoly),
      evalBivZPolyCReal (xs.dropWhile fun c => c.isEmpty).reverse s t =
        evalBivZPolyCReal xs.reverse s t := by
    intro xs
    induction xs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.dropWhile_cons, List.reverse_cons]
      cases hc : c.isEmpty with
      | false => simp [List.reverse_cons]
      | true =>
        have hcnil : c = [] := by
          cases c with | nil => rfl | cons _ _ => simp at hc
        subst hcnil
        simp only [↓reduceIte, evalBivZPolyCReal_snoc, evalZPolyCReal_nil]
        rw [ih]; grind
  have h := haux F.reverse
  simpa using h

public theorem zPolyDivides_refl (a : FmpzPoly) : zPolyDivides a a := by
  refine ⟨zPolyOne, ?_⟩
  rw [zPolyMul_comm, zPolyMul_one]

public theorem zPolyDivides_zero (a : FmpzPoly) : zPolyDivides a [] := by
  refine ⟨[], ?_⟩
  simp [zPolyNormalise, zPolyMul, zPolyMulRaw]

public theorem zPolyDivides_one (a : FmpzPoly) : zPolyDivides zPolyOne a := by
  refine ⟨a, ?_⟩
  rw [zPolyMul_one]

public theorem zPolyDivides_trans {a b c : FmpzPoly}
    (hab : zPolyDivides a b) (hbc : zPolyDivides b c) : zPolyDivides a c := by
  rcases hab with ⟨q1, hq1⟩
  rcases hbc with ⟨q2, hq2⟩
  refine ⟨zPolyMul q2 q1, ?_⟩
  rw [hq2, ← zPolyMul_normalise_right q2 b, hq1, zPolyMul_assoc]

public theorem zPolyDivides_root {a b : FmpzPoly} (h : zPolyDivides a b) (s : CReal)
    (h0 : evalZPolyCReal a s = (0 : CReal)) : evalZPolyCReal b s = (0 : CReal) := by
  rcases h with ⟨q, hq⟩
  rw [← evalZPolyCReal_normalise, hq, evalZPolyCReal_mul, h0]; grind

public theorem zPolyIsGcd_root_dvd {G A B : FmpzPoly} (hg : zPolyIsGcd G A B) (s : CReal)
    (h0 : evalZPolyCReal G s = (0 : CReal)) :
    evalZPolyCReal A s = (0 : CReal) ∧ evalZPolyCReal B s = (0 : CReal) := by
  rcases hg with ⟨_, _, hga, hgb, _⟩
  exact ⟨zPolyDivides_root hga s h0, zPolyDivides_root hgb s h0⟩

public theorem bivIsContentS_nil : bivIsContentS [] [] :=
  ⟨fun _ => rfl, fun h => absurd rfl h, fun _ hc => absurd hc (by simp),
   fun d _ => zPolyDivides_zero d⟩

public theorem bivIsContentS_one_of_prefix {F : BivZPoly} {k : Nat}
    (hFne : F ≠ []) (hk : k ≤ F.length)
    (hMax : ∀ d : FmpzPoly, (∀ i < k, zPolyDivides d (F.getD i [])) → zPolyDivides d zPolyOne) :
    bivIsContentS F zPolyOne := by
  refine ⟨fun h0 => absurd h0 hFne, fun _ => by decide, fun c _ => zPolyDivides_one c, ?_⟩
  intro d hd
  apply hMax d
  intro i hi
  rw [list_getD_lt (by omega)]
  exact hd _ (List.getElem_mem _)

public theorem bivIsContentS_of_prefix {F : BivZPoly} {C : FmpzPoly}
    (hF : bivIsNormal F) (hFne : F ≠ [])
    (hCnil : C = [] → ∀ i < F.length, F.getD i [] = [])
    (hDvd : ∀ i < F.length, zPolyDivides C (F.getD i []))
    (hMax : ∀ d : FmpzPoly, (∀ i < F.length, zPolyDivides d (F.getD i [])) → zPolyDivides d C) :
    bivIsContentS F C := by
  have hCne : C ≠ [] := fun h0 => by
    have hFpos : 0 < F.length := by
      cases F with | nil => exact absurd rfl hFne | cons _ _ => simp
    exact bivIsNormal_last_ne_nil hF hFne (hCnil h0 (F.length - 1) (by omega))
  refine ⟨fun h0 => absurd h0 hFne, fun _ => hCne, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have h := hDvd i hi; rwa [list_getD_lt hi] at h
  · intro d hd
    apply hMax d
    intro i hi; rw [list_getD_lt hi]; exact hd _ (List.getElem_mem hi)

private theorem zPoly_normalise_eq_of_evalCReal {a b : FmpzPoly}
    (h : ∀ x : CReal, evalZPolyCReal a x = evalZPolyCReal b x) :
    zPolyNormalise a = zPolyNormalise b := by
  have hq : qPolyNormalise (zPolyToQ a) = qPolyNormalise (zPolyToQ b) := by
    apply qPolyNormalise_eq_of_getD
    apply qPoly_getD_eq_of_eval_real
    intro x
    have ha : evalQPolyReal (zPolyToQ a) x = evalZPolyCReal a x := by
      have h1 := evalZPolyComplex_eq_evalQPolyComplex a (CComplex.ofReal x)
      rw [evalZPolyComplex_ofReal, evalQPolyComplex_ofReal] at h1
      have h2 := congrArg Prod.fst h1
      change evalZPolyReal a x = evalQPolyReal (zPolyToQ a) x at h2
      rw [← h2, evalZPolyCReal_eq_real]
    have hb : evalQPolyReal (zPolyToQ b) x = evalZPolyCReal b x := by
      have h1 := evalZPolyComplex_eq_evalQPolyComplex b (CComplex.ofReal x)
      rw [evalZPolyComplex_ofReal, evalQPolyComplex_ofReal] at h1
      have h2 := congrArg Prod.fst h1
      change evalZPolyReal b x = evalQPolyReal (zPolyToQ b) x at h2
      rw [← h2, evalZPolyCReal_eq_real]
    rw [ha, hb, h x]
  rw [zPolyToQ_normalise, zPolyToQ_normalise] at hq
  exact zPolyToQ_inj hq

public theorem bivIsPrimitiveS_of_divexact {F Prim : BivZPoly} {C : FmpzPoly}
    (hF : bivIsNormal F) (hFne : F ≠ []) (hCnorm : zPolyIsNormal C)
    (hCont : bivIsContentS F C) (hLen : Prim.length = F.length)
    (hEnt : ∀ (i : Nat) (hi : i < F.length), zPolyMul (Prim[i]'(by omega)) C = F[i]'hi) :
    Prim ≠ [] ∧ bivIsPrimitiveS Prim := by
  have hPrimNe : Prim ≠ [] := fun h0 => by
    rw [h0, List.length_nil] at hLen; exact hFne (List.eq_nil_of_length_eq_zero hLen.symm)
  refine ⟨hPrimNe, fun d hd => ?_⟩
  have hdC : ∀ c ∈ F, zPolyDivides (zPolyMul d C) c := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨q, hq⟩ := hd (Prim[i]'(by omega)) (List.getElem_mem _)
    refine ⟨q, ?_⟩
    rw [← hF.1 _ (List.getElem_mem hi), ← hEnt i hi, ← zPolyMul_normalise_left, hq, zPolyMul_assoc]
  obtain ⟨q, hq⟩ := hCont.2.2.2 (zPolyMul d C) hdC
  have hCne : C ≠ [] := hCont.2.1 hFne
  have hDiffZero : zPolySub (zPolyMul q d) zPolyOne = [] := by
    have hProd0 : zPolyMul (zPolySub (zPolyMul q d) zPolyOne) C = [] := by
      have hN := zPolyIsNormal_mul (zPolySub (zPolyMul q d) zPolyOne) C
      rw [hN]
      have hEq : zPolyNormalise (zPolyMul (zPolySub (zPolyMul q d) zPolyOne) C) =
          zPolyNormalise [] := by
        apply zPoly_normalise_eq_of_evalCReal
        intro x
        rw [evalZPolyCReal_mul, evalZPolyCReal_sub, evalZPolyCReal_mul, evalZPolyCReal_one,
          evalZPolyCReal_nil]
        have hCx := congrArg (fun p => evalZPolyCReal p x) hq
        rw [evalZPolyCReal_normalise, evalZPolyCReal_mul, evalZPolyCReal_mul] at hCx
        grind
      exact hEq
    rcases (zPolyMul_eq_zero_iff _ _).mp hProd0 with h1 | h2
    · rw [← zPolyIsNormal_sub (zPolyMul q d) zPolyOne] at h1; exact h1
    · rw [← hCnorm] at h2; exact absurd h2 hCne
  have hMulOne : zPolyMul q d = zPolyOne := by
    have hEq : zPolyNormalise (zPolyMul q d) = zPolyNormalise zPolyOne := by
      apply zPoly_normalise_eq_of_evalCReal
      intro x
      have h0 := congrArg (fun p => evalZPolyCReal p x) hDiffZero
      rw [evalZPolyCReal_sub, evalZPolyCReal_one, evalZPolyCReal_nil] at h0
      rw [evalZPolyCReal_one]; grind
    rwa [← zPolyIsNormal_mul q d, show zPolyNormalise zPolyOne = zPolyOne from rfl] at hEq
  refine ⟨⟨q, hMulOne.symm⟩, fun hdNorm => ?_⟩
  have hqNe : zPolyNormalise q ≠ [] := fun h0 => by
    rw [← zPolyMul_normalise_left, h0] at hMulOne
    simp [zPolyMul, zPolyMulRaw, zPolyNormalise, zPolyOne] at hMulOne
  have hdNe : d ≠ [] := fun h0 => by
    rw [h0, zPolyMul_comm] at hMulOne
    simp [zPolyMul, zPolyMulRaw, zPolyNormalise, zPolyOne] at hMulOne
  have hml := zPolyMul_lead_length (zPolyIsNormal_normalise q) hdNorm hqNe hdNe
  rw [zPolyMul_normalise_left, hMulOne] at hml
  have hq1 : 1 ≤ (zPolyNormalise q).length := by
    cases h : zPolyNormalise q with | nil => exact absurd h hqNe | cons _ _ => simp
  simp [zPolyOne] at hml; omega

public theorem bivDerivT_of_length_le_one {F : BivZPoly} (h : F.length ≤ 1) :
    bivDerivT F = [] := by
  cases F with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ _ => simp at h

public theorem bivDerivTAux_length (k : Nat) (F : BivZPoly) :
    (bivDerivTAux k F).length = F.length := by
  induction F generalizing k with
  | nil => rfl
  | cons _ rest ih => simp [bivDerivTAux, ih]

public theorem bivDerivTAux_getElem (k : Nat) (F : BivZPoly) (i : Nat) (hi : i < F.length) :
    (bivDerivTAux k F)[i]'(by rw [bivDerivTAux_length]; exact hi) =
      zPolyScale (Int.ofNat (k + i)) (F[i]'hi) := by
  induction F generalizing k i with
  | nil => simp at hi
  | cons c rest ih =>
    cases i with
    | zero =>
      simp only [bivDerivTAux, List.getElem_cons_zero, Nat.add_zero, zPolyScale]
      congr 1; apply List.map_congr_left; intro x _; exact Int.mul_comm x (Int.ofNat k)
    | succ j =>
      simp only [bivDerivTAux, List.getElem_cons_succ]
      rw [ih (k + 1) j (Nat.lt_of_succ_lt_succ hi)]
      congr 2; omega

public theorem bivDerivT_eq_of_entries {F D : BivZPoly} (hF : 1 < F.length)
    (hDlen : D.length = F.length - 1)
    (hDent : ∀ (j : Nat) (hj1 : 1 ≤ j) (hj : j < F.length),
      D[j - 1]'(by omega) = zPolyScale (Int.ofNat j) (F[j]'hj)) :
    bivNormalise D = bivDerivT F := by
  cases F with
  | nil => simp at hF
  | cons c0 rest =>
    simp only [bivDerivT]
    congr 1
    apply List.ext_getElem
    · rw [bivDerivTAux_length]; simp at hDlen; exact hDlen
    · intro i hi1 hi2
      rw [bivDerivTAux_getElem 1 rest i (by rw [bivDerivTAux_length] at hi2; exact hi2)]
      have h := hDent (i + 1) (by omega) (by simp at hDlen; simp; omega)
      simpa [Nat.add_comm] using h

public theorem bivMaxDegS_take_step {F : BivZPoly} {j : Nat} (hj : j < F.length) :
    bivMaxDegS (F.take (j + 1)) =
      max (bivMaxDegS (F.take j)) (if (F[j]'hj).isEmpty then 0 else (F[j]'hj).length - 1) := by
  have hsnoc : F.take (j + 1) = F.take j ++ [F[j]'hj] := List.take_succ_eq_append_getElem hj
  rw [hsnoc]
  have happ : ∀ (A : BivZPoly) (c : FmpzPoly),
      bivMaxDegS (A ++ [c]) = max (bivMaxDegS A) (if c.isEmpty then 0 else c.length - 1) := by
    intro A c
    induction A with
    | nil => simp [bivMaxDegS]
    | cons x xs ih =>
      simp only [List.cons_append, bivMaxDegS, ih]
      omega
  exact happ (F.take j) (F[j]'hj)

public theorem bivMaxDegS_ge {F : BivZPoly} {j : Nat} (hj : j < F.length) (hne : F[j]'hj ≠ []) :
    (F[j]'hj).length - 1 ≤ bivMaxDegS F := by
  induction F generalizing j with
  | nil => simp at hj
  | cons c rest ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hne ⊢
      have hce : c.isEmpty = false := by
        cases c with | nil => exact absurd rfl hne | cons _ _ => rfl
      simp only [bivMaxDegS, hce, Bool.false_eq_true, ↓reduceIte]
      omega
    | succ j' =>
      simp only [List.getElem_cons_succ] at hne ⊢
      have h := ih (Nat.lt_of_succ_lt_succ hj) hne
      simp only [bivMaxDegS]
      omega

/-! ## 3. Exact Rational Specialization Identities (`eval_t_rat` & `eval_s_rat`) -/

private theorem bigRat_den_ne_zero_rat (q : BigRat) :
    Rat.ofInt (Int.ofNat q.den) ≠ (0 : Rat) := by
  intro h0
  have h1 : Int.ofNat q.den = Int.ofNat 0 := Rat.intCast_inj.mp h0
  have h2 : q.den = 0 := Int.ofNat.inj h1
  have hpos := q.den_pos
  omega

private theorem bigRat_den_ne_zero_creal (q : BigRat) :
    CReal.ofRat (Rat.ofInt (Int.ofNat q.den)) ≠ (0 : CReal) := fun h0 =>
  bigRat_den_ne_zero_rat q (CReal.ofRat_inj.mp h0)

private theorem bigRatToCReal_mul_den (q : BigRat) :
    bigRatToCReal q * CReal.ofRat (Rat.ofInt (Int.ofNat q.den)) =
      CReal.ofRat (Rat.ofInt q.num) := by
  unfold bigRatToCReal
  rw [← CReal.ofRat_mul, Rat.div_mul_cancel (bigRat_den_ne_zero_rat q)]

public theorem biv_eval_t_rat_term (t0 : BigRat) (c : FmpzPoly) (d j : Nat) (hjd : j ≤ d)
    (s : CReal) :
    CReal.ofRat (Rat.ofInt (polyIntPow t0.num j * polyIntPow (Int.ofNat t0.den) (d - j))) *
        evalZPolyCReal c s =
      crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat t0.den))) d *
        (crealPow (bigRatToCReal t0) j * evalZPolyCReal c s) := by
  have hpow : crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat t0.den))) j *
      crealPow (bigRatToCReal t0) j = crealPow (CReal.ofRat (Rat.ofInt t0.num)) j := by
    rw [← crealPow_mul]
    have hcancel : CReal.ofRat (Rat.ofInt (Int.ofNat t0.den)) * bigRatToCReal t0 =
        CReal.ofRat (Rat.ofInt t0.num) := by
      rw [CReal.mul_comm, bigRatToCReal_mul_den]
    rw [hcancel]
  have hsplit : crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat t0.den))) d =
      crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat t0.den))) (d - j) *
        crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat t0.den))) j := by
    rw [← crealPow_add, Nat.sub_add_cancel hjd]
  have hmul : CReal.ofRat (Rat.ofInt
      (polyIntPow t0.num j * polyIntPow (Int.ofNat t0.den) (d - j))) =
      crealPow (CReal.ofRat (Rat.ofInt t0.num)) j *
        crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat t0.den))) (d - j) := by
    rw [crealPow_ofRat_int, crealPow_ofRat_int, ← CReal.ofRat_mul]
    congr 1
    change ((polyIntPow t0.num j * polyIntPow (Int.ofNat t0.den) (d - j) : Int) : Rat) =
      (polyIntPow t0.num j : Rat) * (polyIntPow (Int.ofNat t0.den) (d - j) : Rat)
    rw [Rat.intCast_mul]
  rw [hmul, hsplit, ← hpow]; grind

public theorem biv_eval_s_rat_horner_step (s0 : BigRat) (c : FmpzPoly) (k : Nat)
    (hk : k < c.length) (acc : Int)
    (hinv : CReal.ofRat (Rat.ofInt acc) * CReal.ofRat (Rat.ofInt (Int.ofNat s0.den)) =
      crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (c.length - 1 - k) *
        evalZPolyCReal (c.drop (k + 1)) (bigRatToCReal s0)) :
    let acc' := acc * s0.num + (c[k]'hk) * polyIntPow (Int.ofNat s0.den) (c.length - 1 - k)
    CReal.ofRat (Rat.ofInt acc') =
      crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (c.length - 1 - k) *
        evalZPolyCReal (c.drop k) (bigRatToCReal s0) := by
  dsimp only
  have hdrop : c.drop k = (c[k]'hk) :: c.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hq : bigRatToCReal s0 * CReal.ofRat (Rat.ofInt (Int.ofNat s0.den)) =
      CReal.ofRat (Rat.ofInt s0.num) := bigRatToCReal_mul_den s0
  have hstep : CReal.ofRat (Rat.ofInt (acc * s0.num +
        (c[k]'hk) * polyIntPow (Int.ofNat s0.den) (c.length - 1 - k))) =
      CReal.ofRat (Rat.ofInt acc) * CReal.ofRat (Rat.ofInt s0.num) +
        CReal.ofRat (Rat.ofInt (c[k]'hk)) *
          crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (c.length - 1 - k) := by
    rw [crealPow_ofRat_int, ← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add]
    congr 1
    change ((acc * s0.num +
        (c[k]'hk) * polyIntPow (Int.ofNat s0.den) (c.length - 1 - k) : Int) : Rat) =
      (acc : Rat) * (s0.num : Rat) +
        ((c[k]'hk : Int) : Rat) * (polyIntPow (Int.ofNat s0.den) (c.length - 1 - k) : Rat)
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul]
  rw [hstep, ← hq, hdrop]
  simp only [evalZPolyCReal]
  have hmul : CReal.ofRat (Rat.ofInt acc) *
        (bigRatToCReal s0 * CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) =
      (CReal.ofRat (Rat.ofInt acc) * CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) *
        bigRatToCReal s0 := by
    grind
  rw [hmul, hinv]
  generalize crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (c.length - 1 - k) = p,
    evalZPolyCReal (c.drop (k + 1)) (bigRatToCReal s0) = ev,
    bigRatToCReal s0 = x, CReal.ofRat (Rat.ofInt (c[k]'hk)) = ck
  grind

public theorem biv_eval_s_rat_scale_extra (s0 : BigRat) (c : FmpzPoly) (maxDs : Nat)
    (hle : c.length - 1 ≤ maxDs) (acc : Int)
    (hacc : CReal.ofRat (Rat.ofInt acc) =
      crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (c.length - 1) *
        evalZPolyCReal c (bigRatToCReal s0)) :
    CReal.ofRat (Rat.ofInt (acc * polyIntPow (Int.ofNat s0.den) (maxDs - (c.length - 1)))) =
      crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) maxDs *
        evalZPolyCReal c (bigRatToCReal s0) := by
  have hcast : CReal.ofRat (Rat.ofInt
      (acc * polyIntPow (Int.ofNat s0.den) (maxDs - (c.length - 1)))) =
      CReal.ofRat (Rat.ofInt acc) *
        crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (maxDs - (c.length - 1)) := by
    rw [crealPow_ofRat_int, ← CReal.ofRat_mul]
    congr 1
    change ((acc * polyIntPow (Int.ofNat s0.den) (maxDs - (c.length - 1)) : Int) : Rat) =
      (acc : Rat) * (polyIntPow (Int.ofNat s0.den) (maxDs - (c.length - 1)) : Rat)
    rw [Rat.intCast_mul]
  rw [hcast, hacc]
  have hsplit : crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) maxDs =
      crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (c.length - 1) *
        crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (maxDs - (c.length - 1)) := by
    rw [← crealPow_add, Nat.add_sub_cancel' hle]
  rw [hsplit]; grind

public theorem evalZPolyCReal_of_biv_eval_s (F : BivZPoly) (zs : FmpzPoly) (d s0 t : CReal)
    (hlen : zs.length = F.length)
    (hent : ∀ (j : Nat) (h1 : j < zs.length) (h2 : j < F.length),
      CReal.ofRat (Rat.ofInt (zs[j]'h1)) = d * evalZPolyCReal (F[j]'h2) s0) :
    evalZPolyCReal (zPolyNormalise zs) t = d * evalBivZPolyCReal F s0 t := by
  rw [evalZPolyCReal_normalise]
  induction F generalizing zs with
  | nil =>
    cases zs with
    | nil => simp [evalZPolyCReal, evalBivZPolyCReal]; grind
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases zs with
    | nil => simp at hlen
    | cons z zs' =>
      simp only [evalZPolyCReal, evalBivZPolyCReal]
      have h0 := hent 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      have hrest := ih zs' (by simp at hlen; exact hlen) (fun j h1 h2 => by
        simpa using hent (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      rw [h0, hrest]; grind

/-! ## 4. Pseudo-Remainder Algebraic Lemmas (`brep_biv_pseudo_rem_t`) -/

public theorem zPolyMul_ne_nil_of_normal {a b : FmpzPoly} (ha : zPolyIsNormal a)
    (hb : zPolyIsNormal b) (hane : a ≠ []) (hbne : b ≠ []) : zPolyMul a b ≠ [] := by
  intro h0
  rcases (zPolyMul_eq_zero_iff a b).mp h0 with h1 | h1
  · rw [← ha] at h1; exact hane h1
  · rw [← hb] at h1; exact hbne h1

public theorem bivIsNormal_map_mul_nonzero {F : BivZPoly} {lcb : FmpzPoly}
    (hF : bivIsNormal F) (hlcb : zPolyIsNormal lcb) (hlcbNe : lcb ≠ []) :
    bivIsNormal (F.map fun c => zPolyMul c lcb) := by
  apply bivIsNormal_of_take_last
  · intro c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    exact zPolyIsNormal_mul a lcb
  · cases hFn : F with
    | nil => exact Or.inl rfl
    | cons x xs =>
      right
      have hFne : x :: xs ≠ [] := by simp
      have hlast : (x :: xs).getD ((x :: xs).length - 1) [] ≠ [] :=
        bivIsNormal_last_ne_nil (hFn ▸ hF) hFne
      have hlen : ((x :: xs).map fun c => zPolyMul c lcb).length = (x :: xs).length :=
        List.length_map _
      rw [list_getD_lt (by rw [hlen]; simp)]
      simp only [hlen, List.getElem_map]
      have hlastN : zPolyIsNormal ((x :: xs)[(x :: xs).length - 1]'(by simp)) :=
        (hFn ▸ hF).1 _ (List.getElem_mem _)
      have hlastNe : (x :: xs)[(x :: xs).length - 1]'(by simp) ≠ [] := by
        rw [← list_getD_lt (d := []) (by simp)]; exact hlast
      exact zPolyMul_ne_nil_of_normal hlastN hlcb hlastNe hlcbNe

public theorem bivPseudoRem_elim_eval {R B Rnew : BivZPoly}
    (hBne : B ≠ []) (hRB : B.length ≤ R.length)
    (hRlen : Rnew.length = R.length)
    (hRent : ∀ (k : Nat) (hk : k < R.length),
      let dr := R.length - 1
      let db := B.length - 1
      let shift := dr - db
      let lcb := B.getD db []
      let lcr := R.getD dr []
      Rnew[k]'(by omega) =
        if shift ≤ k ∧ k - shift ≤ db then
          zPolySub (zPolyMul (R[k]'hk) lcb) (zPolyMul lcr (B.getD (k - shift) []))
        else
          zPolyMul (R[k]'hk) lcb) :
    let dr := R.length - 1
    let db := B.length - 1
    let shift := dr - db
    let lcb := B.getD db []
    let lcr := R.getD dr []
    (bivNormalise Rnew).length < R.length ∧
    (∀ s t : CReal,
      evalBivZPolyCReal (bivNormalise Rnew) s t =
        evalZPolyCReal lcb s * evalBivZPolyCReal R s t -
          evalZPolyCReal lcr s * crealPow t shift * evalBivZPolyCReal B s t) := by
  intro dr db shift lcb lcr
  have hBpos : 0 < B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
  have hRpos : 0 < R.length := by omega
  have hlastZero : Rnew.getD (Rnew.length - 1) [] = [] := by
    rw [list_getD_lt (by omega)]
    have h := hRent dr (by omega)
    have hidx : Rnew.length - 1 = dr := by omega
    have h1 : Rnew[Rnew.length - 1]'(by omega) = Rnew[dr]'(by omega) := by congr 1
    rw [h1, h]
    dsimp only [dr, db, shift, lcb, lcr]
    have hc1 : (R.length - 1) - (B.length - 1) ≤ R.length - 1 ∧
        (R.length - 1) - ((R.length - 1) - (B.length - 1)) ≤ B.length - 1 := by omega
    rw [ite_eq_left hc1]
    have hsub : (R.length - 1) - ((R.length - 1) - (B.length - 1)) = B.length - 1 := by omega
    rw [hsub]
    have hRdr : R[R.length - 1]'(by omega) = R.getD (R.length - 1) [] :=
      (list_getD_lt (by omega)).symm
    rw [hRdr, zPolyMul_comm (R.getD (R.length - 1) []) (B.getD (B.length - 1) []), zPolySub_self]
  constructor
  · have hlt := bivNormalise_length_lt_of_last_nil (F := Rnew) (by omega) hlastZero
    omega
  · intro s t
    rw [evalBivZPolyCReal_normalise]
    suffices hpref : ∀ (k : Nat), k ≤ R.length →
        evalBivZPolyCReal (Rnew.take k) s t =
          evalZPolyCReal lcb s * evalBivZPolyCReal (R.take k) s t -
            if k ≤ shift then (0 : CReal)
            else evalZPolyCReal lcr s * crealPow t shift *
              evalBivZPolyCReal (B.take (k - shift)) s t by
      have h := hpref R.length (Nat.le_refl _)
      rw [List.take_of_length_le (by omega), List.take_of_length_le (Nat.le_refl _)] at h
      have hnot : ¬ R.length ≤ shift := by dsimp only [shift, dr, db]; omega
      have hBtake : B.take (R.length - shift) = B :=
        List.take_of_length_le (by dsimp only [shift, dr, db]; omega)
      simpa [hnot, hBtake] using h
    intro k; induction k with
    | zero =>
      intro _
      simp only [List.take_zero, evalBivZPolyCReal, Nat.zero_le, ↓reduceIte]
      grind
    | succ j ih =>
      intro hj
      have hjR : j < R.length := by omega
      have hjRn : j < Rnew.length := by omega
      rw [List.take_succ_eq_append_getElem hjRn, evalBivZPolyCReal_snoc,
        List.length_take_of_le (by omega),
        List.take_succ_eq_append_getElem hjR, evalBivZPolyCReal_snoc,
        List.length_take_of_le (by omega), ih (by omega), hRent j hjR]
      by_cases hjs : j < shift
      · have hnot : ¬ (shift ≤ j ∧ j - shift ≤ db) := by omega
        have h2 : j ≤ shift := by omega
        have h3 : j + 1 ≤ shift := by omega
        dsimp only [shift, dr, db] at hnot
        rw [ite_eq_right hnot, ite_eq_left h2, ite_eq_left h3, evalZPolyCReal_mul]
        generalize evalZPolyCReal lcb s = a1, evalBivZPolyCReal (R.take j) s t = a2,
          crealPow t j = a3, evalZPolyCReal (R[j]'hjR) s = a4
        grind
      · have h1 : shift ≤ j := by omega
        have h2 : j - shift ≤ db := by dsimp only [shift, dr, db]; omega
        have h3 : ¬ j + 1 ≤ shift := by omega
        have hjB : j - shift < B.length := by dsimp only [db] at h2; omega
        have hBget : B.getD (j - shift) [] = B[j - shift]'hjB := list_getD_lt hjB
        have hcond : (R.length - 1) - (B.length - 1) ≤ j ∧
            j - ((R.length - 1) - (B.length - 1)) ≤ B.length - 1 := by
          dsimp only [shift, dr, db] at h1 h2; exact ⟨h1, h2⟩
        rw [ite_eq_left hcond, ite_eq_right h3]
        change _ + crealPow t j * evalZPolyCReal
          (zPolySub (zPolyMul (R[j]'hjR) lcb) (zPolyMul lcr (B.getD (j - shift) []))) s = _
        rw [hBget, evalZPolyCReal_sub, evalZPolyCReal_mul, evalZPolyCReal_mul]
        have hsub1 : j + 1 - shift = (j - shift) + 1 := by omega
        rw [hsub1, List.take_succ_eq_append_getElem hjB, evalBivZPolyCReal_snoc,
          List.length_take_of_le (by omega)]
        have hpow : crealPow t j = crealPow t shift * crealPow t (j - shift) := by
          rw [← crealPow_add, Nat.add_sub_cancel' h1]
        by_cases hjeq : j = shift
        · subst hjeq
          simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, List.take_zero, evalBivZPolyCReal_nil,
            crealPow_zero]
          generalize evalZPolyCReal lcb s = a1, evalBivZPolyCReal (R.take shift) s t = a2,
            crealPow t shift = a3, evalZPolyCReal (R[shift]'hjR) s = a4,
            evalZPolyCReal lcr s = a5, evalZPolyCReal (B[0]'(by omega)) s = a6
          grind
        · have hnot : ¬ j ≤ shift := by omega
          simp only [hnot, ↓reduceIte]
          rw [hpow]
          generalize evalZPolyCReal lcb s = a1, evalBivZPolyCReal (R.take j) s t = a2,
            crealPow t shift = a3, crealPow t (j - shift) = a4, evalZPolyCReal (R[j]'hjR) s = a5,
            evalZPolyCReal lcr s = a6, evalBivZPolyCReal (B.take (j - shift)) s t = a7,
            evalZPolyCReal (B[j - shift]'hjB) s = a8
          grind

public theorem bivPseudoRem_quot_step_mul {A B R Q : BivZPoly} {lcb : FmpzPoly} {step : Nat}
    (hQ : ∀ s t : CReal,
      crealPow (evalZPolyCReal lcb s) step * evalBivZPolyCReal A s t =
        evalBivZPolyCReal Q s t * evalBivZPolyCReal B s t + evalBivZPolyCReal R s t) :
    ∀ s t : CReal,
      crealPow (evalZPolyCReal lcb s) (step + 1) * evalBivZPolyCReal A s t =
        evalBivZPolyCReal (Q.map fun c => zPolyMul c lcb) s t * evalBivZPolyCReal B s t +
          evalBivZPolyCReal (R.map fun c => zPolyMul c lcb) s t := by
  intro s t
  rw [crealPow_succ, evalBivZPolyCReal_scale_s, evalBivZPolyCReal_scale_s]
  have h := hQ s t
  grind

public theorem bivPseudoRem_quot_step_elim {A B R R' Q : BivZPoly} {lcb lcr : FmpzPoly}
    {step shift : Nat}
    (hQ : ∀ s t : CReal,
      crealPow (evalZPolyCReal lcb s) step * evalBivZPolyCReal A s t =
        evalBivZPolyCReal Q s t * evalBivZPolyCReal B s t + evalBivZPolyCReal R s t)
    (hR' : ∀ s t : CReal,
      evalBivZPolyCReal R' s t =
        evalZPolyCReal lcb s * evalBivZPolyCReal R s t -
          evalZPolyCReal lcr s * crealPow t shift * evalBivZPolyCReal B s t) :
    ∃ Q' : BivZPoly, ∀ s t : CReal,
      crealPow (evalZPolyCReal lcb s) (step + 1) * evalBivZPolyCReal A s t =
        evalBivZPolyCReal Q' s t * evalBivZPolyCReal B s t + evalBivZPolyCReal R' s t := by
  let Q1 : BivZPoly := Q.map fun c => zPolyMul c lcb
  let Q2 : BivZPoly := List.replicate shift [] ++ [lcr]
  let len := max Q1.length Q2.length
  let Q' : BivZPoly := polyMapRange len fun k => zPolyAdd (Q1.getD k []) (Q2.getD k [])
  refine ⟨Q', fun s t => ?_⟩
  have hQ2eval : evalBivZPolyCReal Q2 s t = evalZPolyCReal lcr s * crealPow t shift := by
    dsimp only [Q2]
    rw [evalBivZPolyCReal_snoc, List.length_replicate]
    have hz : evalBivZPolyCReal (List.replicate shift []) s t = (0 : CReal) :=
      evalBivZPolyCReal_eq_zero_of_all_zero fun c hc => by
        rw [List.mem_replicate] at hc; rw [hc.2]; rfl
    rw [hz]; grind
  have hQ'eval : evalBivZPolyCReal Q' s t =
      evalBivZPolyCReal Q1 s t + evalBivZPolyCReal Q2 s t := by
    suffices ∀ m, m ≤ len →
        evalBivZPolyCReal (polyMapRange m fun k => zPolyAdd (Q1.getD k []) (Q2.getD k [])) s t =
          evalBivZPolyCReal (Q1.take m) s t + evalBivZPolyCReal (Q2.take m) s t by
      have h := this len (Nat.le_refl _)
      rw [List.take_of_length_le (Nat.le_max_left _ _),
        List.take_of_length_le (Nat.le_max_right _ _)] at h
      exact h
    intro m; induction m with
    | zero => intro _; simp [polyMapRange, polyMapRangeAux, evalBivZPolyCReal]; grind
    | succ k ih =>
      intro hk
      have hsnoc : polyMapRange (k + 1) (fun i => zPolyAdd (Q1.getD i []) (Q2.getD i [])) =
          polyMapRange k (fun i => zPolyAdd (Q1.getD i []) (Q2.getD i [])) ++
            [zPolyAdd (Q1.getD k []) (Q2.getD k [])] := by
        apply List.ext_getElem
        · simp [biv_polyMapRange_length]
        · intro i hi1 hi2
          rw [biv_polyMapRange_getElem]
          by_cases hik : i < k
          · rw [List.getElem_append_left (by rw [biv_polyMapRange_length]; exact hik),
              biv_polyMapRange_getElem]
          · have hieq : i = k := by simp [biv_polyMapRange_length] at hi1; omega
            subst hieq
            rw [List.getElem_append_right (by rw [biv_polyMapRange_length]; exact Nat.le_refl _)]
            simp [biv_polyMapRange_length]
      have htakeStep : ∀ (L : BivZPoly),
          evalBivZPolyCReal (L.take (k + 1)) s t =
            evalBivZPolyCReal (L.take k) s t + crealPow t k * evalZPolyCReal (L.getD k []) s := by
        intro L
        by_cases hkL : k < L.length
        · rw [List.take_succ_eq_append_getElem hkL, evalBivZPolyCReal_snoc,
            List.length_take_of_le (by omega), list_getD_lt hkL]
        · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
            list_getD_eq_zero_of_le (by omega), evalZPolyCReal_nil]; grind
      rw [hsnoc, evalBivZPolyCReal_snoc, biv_polyMapRange_length, ih (by omega),
        evalZPolyCReal_add, htakeStep Q1, htakeStep Q2]
      generalize evalBivZPolyCReal (Q1.take k) s t = a1, evalBivZPolyCReal (Q2.take k) s t = a2,
        crealPow t k = a3, evalZPolyCReal (Q1.getD k []) s = a4,
        evalZPolyCReal (Q2.getD k []) s = a5
      grind
  rw [hQ'eval, hQ2eval, evalBivZPolyCReal_scale_s, hR' s t, crealPow_succ]
  have h := hQ s t
  grind

/-! ## 5. Collins–Brown Subresultant PRS Soundness (`brep_biv_subresultant_res_t`) -/

/-- Specialize bivariate polynomial `F ∈ ℤ[s][t]` at integer `s = n : Int`,
yielding `F(n, t) ∈ ℤ[t]`. -/
public abbrev evalBivS (F : BivZPoly) (n : Int) : FmpzPoly :=
  bivEvalSInt F n

public theorem evalBivS_length (F : BivZPoly) (n : Int) : (evalBivS F n).length = F.length :=
  List.length_map _

public theorem evalBivS_isNormal {F : BivZPoly} {n : Int} (hFne : F ≠ [])
    (hlc : evalZPolyInt (F.getD (F.length - 1) []) n ≠ 0) :
    zPolyIsNormal (evalBivS F n) ∧
    (evalBivS F n).length = F.length ∧
    zPolyLead (evalBivS F n) = evalZPolyInt (F.getD (F.length - 1) []) n := by
  have hlen : (evalBivS F n).length = F.length := List.length_map _
  have hFpos : 0 < F.length := by cases F with | nil => exact absurd rfl hFne | cons _ _ => simp
  have hlast : (evalBivS F n).getD ((evalBivS F n).length - 1) 0 =
      evalZPolyInt (F.getD (F.length - 1) []) n := by
    rw [list_getD_lt (by omega), list_getD_lt (by omega)]
    simp [evalBivS, bivEvalSInt]
  have hnorm : zPolyIsNormal (evalBivS F n) := by
    apply zPolyIsNormal_of_last_ne_zero
    exact Or.inr (by rw [hlast]; exact hlc)
  refine ⟨hnorm, hlen, ?_⟩
  have hne : evalBivS F n ≠ [] := fun h => by rw [h] at hlen; simp at hlen; omega
  rw [zPolyLead_eq_getD hnorm hne, hlast]

public theorem evalZPolyCReal_evalBivS (F : BivZPoly) (n : Int) (t : CReal) :
    evalZPolyCReal (evalBivS F n) t = evalBivZPolyCReal F (CReal.ofRat (Rat.ofInt n)) t := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change CReal.ofRat (Rat.ofInt (evalZPolyInt c n)) + t * evalZPolyCReal (evalBivS cs n) t =
      evalZPolyCReal c (CReal.ofRat (Rat.ofInt n)) +
        t * evalBivZPolyCReal cs (CReal.ofRat (Rat.ofInt n)) t
    rw [evalZPolyCReal_int, ih]

public theorem evalBivS_pseudoRem {A B Rem : BivZPoly} {n : Int}
    (hBne : B ≠ []) (hAB : B.length ≤ A.length) (hRemLt : Rem.length < B.length)
    (hlcA : evalZPolyInt (A.getD (A.length - 1) []) n ≠ 0)
    (hlcB : evalZPolyInt (B.getD (B.length - 1) []) n ≠ 0)
    (hRemNorm : Rem = [] ∨ evalZPolyInt (Rem.getD (Rem.length - 1) []) n ≠ 0)
    (hEq : ∃ Q : BivZPoly, ∀ s t : CReal,
      crealPow (evalZPolyCReal (B.getD (B.length - 1) []) s)
        (if A.length < B.length then 0 else A.length - B.length + 1) *
        evalBivZPolyCReal A s t =
      evalBivZPolyCReal Q s t * evalBivZPolyCReal B s t + evalBivZPolyCReal Rem s t) :
    zPolyPseudoRemSpec (evalBivS Rem n) (evalBivS A n) (evalBivS B n) := by
  have hAne : A ≠ [] := fun h => by
    rw [h] at hAB; cases B with | nil => exact absurd rfl hBne | cons _ _ => simp at hAB
  obtain ⟨hAn, hAlen, _⟩ := evalBivS_isNormal hAne hlcA
  obtain ⟨hBn, hBlen, hBlead⟩ := evalBivS_isNormal hBne hlcB
  have hRn : zPolyIsNormal (evalBivS Rem n) := by
    rcases hRemNorm with rfl | hlcR
    · rfl
    · by_cases hR0 : Rem = []
      · subst hR0; rfl
      · exact (evalBivS_isNormal hR0 hlcR).1
  obtain ⟨Q, hQ⟩ := hEq
  have hBnNe : evalBivS B n ≠ [] := fun h => by
    rw [h] at hBlen; cases B with | nil => exact absurd rfl hBne | cons _ _ => simp at hBlen
  refine ⟨by rwa [← hBn], hRn, Or.inr (by rw [← hBn, evalBivS_length, hBlen]; exact hRemLt),
    evalBivS Q n, ?_⟩
  rw [← hAn, ← hBn, hAlen, hBlen, hBlead]
  have hnorm1 : zPolyIsNormal (zPolyScale (polyIntPow (evalZPolyInt (B.getD (B.length - 1) []) n)
      (if A.length < B.length then 0 else A.length - B.length + 1)) (evalBivS A n)) :=
    zPolyIsNormal_scale _ _
  have hnorm2 :
      zPolyIsNormal (zPolyAdd (zPolyMul (evalBivS Q n) (evalBivS B n)) (evalBivS Rem n)) :=
    zPolyIsNormal_add _ _
  rw [hnorm1, hnorm2]
  apply zPoly_normalise_eq_of_evalCReal
  intro t
  rw [evalZPolyCReal_scale, evalZPolyCReal_add, evalZPolyCReal_mul,
    evalZPolyCReal_evalBivS, evalZPolyCReal_evalBivS, evalZPolyCReal_evalBivS,
    evalZPolyCReal_evalBivS, ← crealPow_ofRat_int, ← evalZPolyCReal_int]
  exact hQ (CReal.ofRat (Rat.ofInt n)) t

public theorem evalZPolyInt_mul (a b : FmpzPoly) (n : Int) :
    evalZPolyInt (zPolyMul a b) n = evalZPolyInt a n * evalZPolyInt b n := by
  have h := evalZPolyCReal_mul a b (CReal.ofRat (Rat.ofInt n))
  rw [evalZPolyCReal_int, evalZPolyCReal_int, evalZPolyCReal_int, ← CReal.ofRat_mul] at h
  have hr := CReal.ofRat_inj.mp h
  change ((evalZPolyInt (zPolyMul a b) n : Int) : Rat) =
    (evalZPolyInt a n : Rat) * (evalZPolyInt b n : Rat) at hr
  rw [← Rat.intCast_mul] at hr
  exact Rat.intCast_inj.mp hr

public theorem evalZPolyInt_neg (a : FmpzPoly) (n : Int) :
    evalZPolyInt (zPolyNeg a) n = -evalZPolyInt a n := by
  have h := evalZPolyCReal_neg a (CReal.ofRat (Rat.ofInt n))
  rw [evalZPolyCReal_int, evalZPolyCReal_int, ← CReal.ofRat_neg] at h
  have hr := CReal.ofRat_inj.mp h
  change ((evalZPolyInt (zPolyNeg a) n : Int) : Rat) = -(evalZPolyInt a n : Rat) at hr
  rw [← Rat.intCast_neg] at hr
  exact Rat.intCast_inj.mp hr

public theorem evalZPolyInt_one (n : Int) : evalZPolyInt zPolyOne n = 1 := by
  simp [zPolyOne, evalZPolyInt]

public theorem evalZPolyInt_nil (n : Int) : evalZPolyInt [] n = 0 := rfl

public theorem biv_subres_init_inv {F G A B : BivZPoly} {sign : BitVec 64}
    (hF : bivIsNormal F) (hG : bivIsNormal G) (hF2 : 2 ≤ F.length) (hG2 : 2 ≤ G.length)
    (hCase : (F.length ≥ G.length ∧ A = F ∧ B = G ∧ sign = 0#64) ∨
      (F.length < G.length ∧ A = G ∧ B = F ∧
        sign = if ((BitVec.ofNat 64 (F.length - 1) &&&
            BitVec.ofNat 64 (G.length - 1)) &&& 1#64) ≠ 0#64
               then 1#64 else 0#64)) :
    let lcF := F.getD (F.length - 1) []
    let lcG := G.getD (G.length - 1) []
    let Bad := zPolyMul lcF lcG
    let sgn : Rat := if sign = 0#64 then 1 else -1
    zPolyIsNormal Bad ∧ Bad ≠ [] ∧
    (∀ n : Int, evalZPolyInt Bad n ≠ 0 →
      evalZPolyInt lcF n ≠ 0 ∧ evalZPolyInt lcG n ≠ 0 ∧
      evalZPolyInt (A.getD (A.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (B.getD (B.length - 1) []) n ≠ 0 ∧
      evalZPolyInt zPolyOne n ≠ 0 ∧
      (zPolyResultant (evalBivS F n) (evalBivS G n) : Rat) =
        sgn * (zPolyResultant (evalBivS A n) (evalBivS B n) : Rat) /
          ((evalZPolyInt zPolyOne n : Rat) ^ (B.length - 1) *
            (evalZPolyInt zPolyOne n : Rat) ^ (A.length - 1 - 1))) := by
  intro lcF lcG Bad sgn
  have hFne : F ≠ [] := by cases F with | nil => simp at hF2 | cons _ _ => simp
  have hGne : G ≠ [] := by cases G with | nil => simp at hG2 | cons _ _ => simp
  have hlcF_n : zPolyIsNormal lcF := by
    dsimp only [lcF]; rw [list_getD_lt (by omega)]; exact hF.1 _ (List.getElem_mem _)
  have hlcG_n : zPolyIsNormal lcG := by
    dsimp only [lcG]; rw [list_getD_lt (by omega)]; exact hG.1 _ (List.getElem_mem _)
  have hlcF_ne : lcF ≠ [] := bivIsNormal_last_ne_nil hF hFne
  have hlcG_ne : lcG ≠ [] := bivIsNormal_last_ne_nil hG hGne
  refine ⟨zPolyIsNormal_mul lcF lcG, zPolyMul_ne_nil_of_normal hlcF_n hlcG_n hlcF_ne hlcG_ne, ?_⟩
  intro n hBad
  rw [evalZPolyInt_mul] at hBad
  have h1 : evalZPolyInt lcF n ≠ 0 := fun h => hBad (by simp [h])
  have h2 : evalZPolyInt lcG n ≠ 0 := fun h => hBad (by simp [h])
  have hpow1 : ∀ k : Nat, ((1 : Int) : Rat) ^ k = (1 : Rat) := fun k => by
    induction k with
    | zero => rw [Rat.pow_zero]
    | succ t iht => rw [Rat.pow_succ, iht]; grind
  have h1z : evalZPolyInt zPolyOne n = 1 := evalZPolyInt_one n
  simp only [← qRes_eq_zPolyResultant]
  rcases hCase with ⟨_, hAF, hBG, hS0⟩ | ⟨_, hAG, hBF, hS1⟩
  · rw [hAF, hBG]
    refine ⟨h1, h2, h1, h2, by omega, ?_⟩
    simp only [sgn, hS0, ↓reduceIte, h1z, hpow1]; grind
  · rw [hAG, hBF]
    refine ⟨h1, h2, h2, h1, by omega, ?_⟩
    obtain ⟨hFn, hFlen, _⟩ := evalBivS_isNormal hFne h1
    obtain ⟨hGn, hGlen, _⟩ := evalBivS_isNormal hGne h2
    rw [qRes_swap hFn hGn, hFlen, hGlen, h1z, hpow1, hpow1]
    have hbit := bv_and_and_one_ne_zero (F.length - 1) (G.length - 1)
    dsimp only [sgn]; rw [hS1]
    by_cases hpar : ((F.length - 1) * (G.length - 1)) % 2 = 0
    · have hf : ¬ (((BitVec.ofNat 64 (F.length - 1) &&&
          BitVec.ofNat 64 (G.length - 1)) &&& 1#64) ≠ 0#64) :=
        fun h => (hbit.mp h) hpar
      rw [ite_eq_right hf, ite_eq_left hpar, ite_eq_left rfl]; grind
    · have ht : ((BitVec.ofNat 64 (F.length - 1) &&&
          BitVec.ofNat 64 (G.length - 1)) &&& 1#64) ≠ 0#64 :=
        hbit.mpr hpar
      rw [ite_eq_left ht, ite_eq_right hpar,
        ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]; grind

public theorem biv_subres_div_step {R R' : BivZPoly} {div : FmpzPoly}
    (hR : bivIsNormal R) (hRne : R ≠ [])
    (hR'len : R'.length = R.length)
    (hR'ent : ∀ (j : Nat) (hj : j < R.length),
      zPolyIsNormal (R'[j]'(by omega)) ∧ zPolyMul (R'[j]'(by omega)) div = R[j]'hj) :
    bivIsNormal R' ∧ R' ≠ [] ∧ bivNormalise R' = R' ∧
    (∀ (n : Int), evalZPolyInt div n ≠ 0 →
      evalZPolyInt (R.getD (R.length - 1) []) n ≠ 0 →
      evalZPolyInt (R'.getD (R'.length - 1) []) n ≠ 0 ∧
      zPolyScale (evalZPolyInt div n) (evalBivS R' n) = evalBivS R n) := by
  have hRpos : 0 < R.length := by cases R with | nil => exact absurd rfl hRne | cons _ _ => simp
  have hR'ne : R' ≠ [] := fun h => by rw [h] at hR'len; simp at hR'len; omega
  have hlast : R'.getD (R'.length - 1) [] ≠ [] := by
    intro h0
    have hmul := (hR'ent (R.length - 1) (by omega)).2
    rw [list_getD_lt (by omega)] at h0
    have hidx : R'.length - 1 = R.length - 1 := by omega
    have h1 : R'[R.length - 1]'(by omega) = [] := by
      have h2 : R'[R'.length - 1]'(by omega) = R'[R.length - 1]'(by omega) := by congr 1
      rw [← h2]; exact h0
    rw [h1] at hmul
    have hRlast := bivIsNormal_last_ne_nil hR hRne
    rw [list_getD_lt (by omega)] at hRlast
    have hz : zPolyMul [] div = [] := by simp [zPolyMul, zPolyMulRaw, zPolyNormalise]
    exact hRlast (hmul.symm.trans hz)
  have hR'norm : bivIsNormal R' := by
    apply bivIsNormal_of_take_last
    · intro c hc
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      exact (hR'ent j (by omega)).1
    · exact Or.inr hlast
  refine ⟨hR'norm, hR'ne, bivNormalise_idemp_of_isNormal hR'norm, ?_⟩
  intro n hdivn hRln
  have hlastMul : evalZPolyInt (R'.getD (R'.length - 1) []) n * evalZPolyInt div n =
      evalZPolyInt (R.getD (R.length - 1) []) n := by
    rw [← evalZPolyInt_mul, list_getD_lt (by omega), list_getD_lt (by omega)]
    have hidx : R'.length - 1 = R.length - 1 := by omega
    have h1 : R'[R'.length - 1]'(by omega) = R'[R.length - 1]'(by omega) := by congr 1
    rw [h1, (hR'ent (R.length - 1) (by omega)).2]
  have hR'ln : evalZPolyInt (R'.getD (R'.length - 1) []) n ≠ 0 := fun h0 => by
    rw [h0, Int.zero_mul] at hlastMul; exact hRln hlastMul.symm
  refine ⟨hR'ln, ?_⟩
  obtain ⟨hRn, _, _⟩ := evalBivS_isNormal hRne hRln
  have hScN : zPolyIsNormal (zPolyScale (evalZPolyInt div n) (evalBivS R' n)) :=
    zPolyIsNormal_scale _ _
  rw [hScN, hRn]
  apply zPoly_normalise_eq_of_evalCReal
  intro t
  rw [evalZPolyCReal_scale, evalZPolyCReal_evalBivS, evalZPolyCReal_evalBivS]
  have hmap : R = R'.map (fun c => zPolyMul c div) := by
    apply List.ext_getElem
    · simp [hR'len]
    · intro j hj1 hj2
      simp only [List.getElem_map]
      exact (hR'ent j hj1).2.symm
  have hmapEval : evalBivZPolyCReal R (CReal.ofRat (Rat.ofInt n)) t =
      evalBivZPolyCReal (R'.map fun c => zPolyMul c div) (CReal.ofRat (Rat.ofInt n)) t :=
    congrArg (fun L => evalBivZPolyCReal L _ t) hmap
  rw [hmapEval, evalBivZPolyCReal_scale_s, evalZPolyCReal_int]

public theorem biv_subres_step_inv {F G A B R R' : BivZPoly}
    {gP hP hP' div Bad : FmpzPoly} {sign sign' : BitVec 64}
    (hBne : B ≠ []) (hB2 : 2 ≤ B.length) (hBA : B.length ≤ A.length)
    (hR : bivIsNormal R) (hRne : R ≠ []) (hRlt : R.length < B.length)
    (hR'ne : R' ≠ []) (hR'len : R'.length = R.length)
    (hBadN : zPolyIsNormal Bad) (hBadNe : Bad ≠ [])
    (hSign : sign = 0#64 ∨ sign = 1#64)
    (hSign' : sign' = if ((BitVec.ofNat 64 (A.length - 1) &&&
        BitVec.ofNat 64 (B.length - 1)) &&& 1#64) ≠ 0#64
                      then sign ^^^ 1#64 else sign)
    (hPrem : ∃ Q : BivZPoly, ∀ s t : CReal,
      crealPow (evalZPolyCReal (B.getD (B.length - 1) []) s)
        (if A.length < B.length then 0 else A.length - B.length + 1) *
        evalBivZPolyCReal A s t =
      evalBivZPolyCReal Q s t * evalBivZPolyCReal B s t + evalBivZPolyCReal R s t)
    (hDivVal : ∀ n : Int, (evalZPolyInt div n : Rat) =
      (evalZPolyInt gP n : Rat) * (evalZPolyInt hP n : Rat) ^ (A.length - B.length))
    (hR'Div : ∀ n : Int, evalZPolyInt div n ≠ 0 →
      evalZPolyInt (R.getD (R.length - 1) []) n ≠ 0 →
      evalZPolyInt (R'.getD (R'.length - 1) []) n ≠ 0 ∧
      zPolyScale (evalZPolyInt div n) (evalBivS R' n) = evalBivS R n)
    (hH' : (A.length - B.length = 0 ∧ hP' = hP) ∨
      (1 ≤ A.length - B.length ∧
        ∀ n : Int, (evalZPolyInt hP' n : Rat) *
            (evalZPolyInt hP n : Rat) ^ (A.length - B.length - 1) =
          (evalZPolyInt (B.getD (B.length - 1) []) n : Rat) ^ (A.length - B.length)))
    (hInv : ∀ n : Int, evalZPolyInt Bad n ≠ 0 →
      evalZPolyInt (F.getD (F.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (G.getD (G.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (A.getD (A.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (B.getD (B.length - 1) []) n ≠ 0 ∧
      evalZPolyInt gP n ≠ 0 ∧
      evalZPolyInt hP n ≠ 0 ∧
      (zPolyResultant (evalBivS F n) (evalBivS G n) : Rat) =
        (if sign = 0#64 then (1 : Rat) else -1) *
          (zPolyResultant (evalBivS A n) (evalBivS B n) : Rat) /
          ((evalZPolyInt gP n : Rat) ^ (B.length - 1) *
            (evalZPolyInt hP n : Rat) ^ (A.length - 1 - 1))) :
    let lcR := R.getD (R.length - 1) []
    let Bad' := zPolyMul Bad lcR
    let gP' := B.getD (B.length - 1) []
    zPolyIsNormal Bad' ∧ Bad' ≠ [] ∧ (sign' = 0#64 ∨ sign' = 1#64) ∧
    (∀ n : Int, evalZPolyInt Bad' n ≠ 0 →
      evalZPolyInt (F.getD (F.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (G.getD (G.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (B.getD (B.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (R'.getD (R'.length - 1) []) n ≠ 0 ∧
      evalZPolyInt gP' n ≠ 0 ∧
      evalZPolyInt hP' n ≠ 0 ∧
      (zPolyResultant (evalBivS F n) (evalBivS G n) : Rat) =
        (if sign' = 0#64 then (1 : Rat) else -1) *
          (zPolyResultant (evalBivS B n) (evalBivS R' n) : Rat) /
          ((evalZPolyInt gP' n : Rat) ^ (R'.length - 1) *
            (evalZPolyInt hP' n : Rat) ^ (B.length - 1 - 1))) := by
  intro lcR Bad' gP'
  have hRpos : 0 < R.length := by cases R with | nil => exact absurd rfl hRne | cons _ _ => simp
  have hlcR_n : zPolyIsNormal lcR := by
    dsimp only [lcR]; rw [list_getD_lt (by omega)]; exact hR.1 _ (List.getElem_mem _)
  have hlcR_ne : lcR ≠ [] := bivIsNormal_last_ne_nil hR hRne
  have hSign'01 : sign' = 0#64 ∨ sign' = 1#64 := by
    rw [hSign']; split
    · rcases hSign with rfl | rfl <;> decide
    · exact hSign
  refine ⟨zPolyIsNormal_mul Bad lcR, zPolyMul_ne_nil_of_normal hBadN hlcR_n hBadNe hlcR_ne,
    hSign'01, ?_⟩
  intro n hBad'
  rw [evalZPolyInt_mul] at hBad'
  have hBadn : evalZPolyInt Bad n ≠ 0 := fun h => hBad' (by simp [h])
  have hlcRn : evalZPolyInt lcR n ≠ 0 := fun h => hBad' (by simp [h])
  obtain ⟨hFn, hGn, hAn, hBn, hgn, hhn, hResEq⟩ := hInv n hBadn
  simp only [← qRes_eq_zPolyResultant] at hResEq ⊢
  have hAne : A ≠ [] := fun h => by rw [h, List.length_nil] at hBA; omega
  obtain ⟨hAnN, hAlen, _⟩ := evalBivS_isNormal hAne hAn
  obtain ⟨hBnN, hBlen, hBlead⟩ := evalBivS_isNormal hBne hBn
  obtain ⟨hRnN, hRlen, _⟩ := evalBivS_isNormal hRne hlcRn
  have hgnR : (evalZPolyInt gP n : Rat) ≠ 0 := fun h => hgn (Rat.intCast_inj.mp h)
  have hhnR : (evalZPolyInt hP n : Rat) ≠ 0 := fun h => hhn (Rat.intCast_inj.mp h)
  have hdivn : evalZPolyInt div n ≠ 0 := by
    intro h0
    have h1 := hDivVal n
    rw [h0] at h1
    have hne : (evalZPolyInt gP n : Rat) *
        (evalZPolyInt hP n : Rat) ^ (A.length - B.length) ≠ 0 := by
      have hp : ∀ k : Nat, (evalZPolyInt hP n : Rat) ^ k ≠ 0 := fun k => by
        induction k with
        | zero => rw [Rat.pow_zero]; decide
        | succ t iht =>
          rw [Rat.pow_succ]; intro hm
          rcases Rat.mul_eq_zero.mp hm with h1 | h2
          · exact iht h1
          · exact hhnR h2
      intro hm; rcases Rat.mul_eq_zero.mp hm with h1 | h2
      · exact hgnR h1
      · exact hp _ h2
    exact hne h1.symm
  obtain ⟨hR'ln, hSc⟩ := hR'Div n hdivn hlcRn
  obtain ⟨hR'nN, hR'lenS, _⟩ := evalBivS_isNormal hR'ne hR'ln
  have hpr : zPolyPseudoRemSpec (evalBivS R n) (evalBivS A n) (evalBivS B n) :=
    evalBivS_pseudoRem hBne hBA hRlt hAn hBn (Or.inr hlcRn) hPrem
  have hRneS : evalBivS R n ≠ [] := by
    cases R with | nil => exact absurd rfl hRne | cons _ _ => simp [evalBivS, bivEvalSInt]
  have hStep := subresultant_step_inv
    (u := evalBivS A n) (v := evalBivS B n) (r := evalBivS R n) (v' := evalBivS R' n)
    (g := (evalZPolyInt gP n : Rat)) (h := (evalZPolyInt hP n : Rat))
    (h' := (evalZPolyInt hP' n : Rat))
    (sgn := if sign = 0#64 then (1 : Rat) else -1)
    hAnN hBnN hRnN hR'nN (by omega) (by omega) hRneS (by omega) hgnR hhnR
    ⟨evalZPolyInt div n, by rw [hAlen, hBlen]; exact hDivVal n, hSc⟩
    hpr
    (by
      rw [hAlen, hBlen, hBlead]
      rcases hH' with ⟨h0, rfl⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h0, rfl⟩
      · exact Or.inr ⟨h1, h2 n⟩)
  obtain ⟨_, hh'R, hEqStep⟩ := hStep
  have hh'Z : evalZPolyInt hP' n ≠ 0 := fun h0 => hh'R (by rw [h0]; rfl)
  refine ⟨hFn, hGn, hBn, hR'ln, hBn, hh'Z, ?_⟩
  rw [hAlen, hBlen, hR'lenS, hBlead] at hEqStep
  rw [hResEq, ← hEqStep]
  have hbit := bv_and_and_one_ne_zero (A.length - 1) (B.length - 1)
  have hsgnEq : (if sign' = 0#64 then (1 : Rat) else -1) =
      (if ((A.length - 1) * (B.length - 1)) % 2 = 0 then
        (if sign = 0#64 then (1 : Rat) else -1)
      else -(if sign = 0#64 then (1 : Rat) else -1)) := by
    rw [hSign']
    by_cases hpar : ((A.length - 1) * (B.length - 1)) % 2 = 0
    · have hf : ¬ (((BitVec.ofNat 64 (A.length - 1) &&&
          BitVec.ofNat 64 (B.length - 1)) &&& 1#64) ≠ 0#64) :=
        fun h => (hbit.mp h) hpar
      rw [ite_eq_right hf, ite_eq_left hpar]
    · have ht : ((BitVec.ofNat 64 (A.length - 1) &&&
          BitVec.ofNat 64 (B.length - 1)) &&& 1#64) ≠ 0#64 :=
        hbit.mpr hpar
      rw [ite_eq_left ht, ite_eq_right hpar]
      rcases hSign with rfl | rfl <;> decide
  rw [hsgnEq]

public theorem biv_subres_zero_eq {F G A B : BivZPoly} {gP hP Bad : FmpzPoly}
    {sign : BitVec 64}
    (hBne : B ≠ []) (hB2 : 2 ≤ B.length) (hBA : B.length ≤ A.length)
    (hPrem : ∃ Q : BivZPoly, ∀ s t : CReal,
      crealPow (evalZPolyCReal (B.getD (B.length - 1) []) s)
        (if A.length < B.length then 0 else A.length - B.length + 1) *
        evalBivZPolyCReal A s t =
      evalBivZPolyCReal Q s t * evalBivZPolyCReal B s t + evalBivZPolyCReal [] s t)
    (hInv : ∀ n : Int, evalZPolyInt Bad n ≠ 0 →
      evalZPolyInt (F.getD (F.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (G.getD (G.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (A.getD (A.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (B.getD (B.length - 1) []) n ≠ 0 ∧
      evalZPolyInt gP n ≠ 0 ∧
      evalZPolyInt hP n ≠ 0 ∧
      (zPolyResultant (evalBivS F n) (evalBivS G n) : Rat) =
        (if sign = 0#64 then (1 : Rat) else -1) *
          (zPolyResultant (evalBivS A n) (evalBivS B n) : Rat) /
          ((evalZPolyInt gP n : Rat) ^ (B.length - 1) *
            (evalZPolyInt hP n : Rat) ^ (A.length - 1 - 1))) :
    ∀ n : Int, evalZPolyInt Bad n ≠ 0 →
      evalZPolyInt (F.getD (F.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (G.getD (G.length - 1) []) n ≠ 0 ∧
      (evalZPolyInt [] n : Rat) = (zPolyResultant (evalBivS F n) (evalBivS G n) : Rat) := by
  intro n hBad
  obtain ⟨hFn, hGn, hAn, hBn, _, _, hResEq⟩ := hInv n hBad
  refine ⟨hFn, hGn, ?_⟩
  simp only [← qRes_eq_zPolyResultant] at hResEq ⊢
  have hAne : A ≠ [] := fun h => by rw [h, List.length_nil] at hBA; omega
  obtain ⟨hAnN, hAlen, _⟩ := evalBivS_isNormal hAne hAn
  obtain ⟨hBnN, hBlen, hBlead⟩ := evalBivS_isNormal hBne hBn
  have hpr := evalBivS_pseudoRem hBne hBA (by simp; omega : ([] : BivZPoly).length < B.length)
    hAn hBn (Or.inl rfl) hPrem
  rcases hpr with ⟨_, _, _, q, hqEq⟩
  rw [← hAnN, ← hBnN] at hqEq
  have hcNe : polyIntPow (zPolyLead (evalBivS B n))
      (if (evalBivS A n).length < (evalBivS B n).length then 0
       else (evalBivS A n).length - (evalBivS B n).length + 1) ≠ 0 := by
    have hl : zPolyLead (evalBivS B n) ≠ 0 := by rw [hBlead]; exact hBn
    generalize (if (evalBivS A n).length < (evalBivS B n).length then 0
      else (evalBivS A n).length - (evalBivS B n).length + 1) = e
    induction e with
    | zero => simp [polyIntPow]
    | succ k ih =>
      simp only [polyIntPow]; intro hm
      rcases Int.mul_eq_zero.mp hm with h1 | h2
      · exact hl h1
      · exact ih h2
  have hqr0 : qRes (evalBivS A n) (evalBivS B n) = 0 :=
    (qRes_pseudoRem hcNe hAnN hBnN (r := []) rfl (by omega) (by omega) (Or.inl rfl) hqEq).1 rfl
  rw [hResEq, hqr0]; change (0 : Rat) = _; grind

public theorem biv_subres_final_eq {F G A : BivZPoly} {b0 gP hP Res Bad : FmpzPoly}
    {sign : BitVec 64}
    (hA2 : 2 ≤ A.length)
    (hFinal : ∀ n : Int,
      (evalZPolyInt Res n : Rat) * (evalZPolyInt hP n : Rat) ^ (A.length - 1 - 1) =
        (if sign = 0#64 then (1 : Rat) else -1) * (evalZPolyInt b0 n : Rat) ^ (A.length - 1))
    (hInv : ∀ n : Int, evalZPolyInt Bad n ≠ 0 →
      evalZPolyInt (F.getD (F.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (G.getD (G.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (A.getD (A.length - 1) []) n ≠ 0 ∧
      evalZPolyInt b0 n ≠ 0 ∧
      evalZPolyInt gP n ≠ 0 ∧
      evalZPolyInt hP n ≠ 0 ∧
      (zPolyResultant (evalBivS F n) (evalBivS G n) : Rat) =
        (if sign = 0#64 then (1 : Rat) else -1) *
          (zPolyResultant (evalBivS A n) (evalBivS [b0] n) : Rat) /
          ((evalZPolyInt gP n : Rat) ^ (([b0] : BivZPoly).length - 1) *
            (evalZPolyInt hP n : Rat) ^ (A.length - 1 - 1))) :
    ∀ n : Int, evalZPolyInt Bad n ≠ 0 →
      evalZPolyInt (F.getD (F.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (G.getD (G.length - 1) []) n ≠ 0 ∧
      (evalZPolyInt Res n : Rat) = (zPolyResultant (evalBivS F n) (evalBivS G n) : Rat) := by
  intro n hBad
  obtain ⟨hFn, hGn, hAn, hb0n, _, hhn, hResEq⟩ := hInv n hBad
  refine ⟨hFn, hGn, ?_⟩
  simp only [← qRes_eq_zPolyResultant] at hResEq ⊢
  have hAne : A ≠ [] := by cases A with | nil => simp at hA2 | cons _ _ => simp
  obtain ⟨hAnN, hAlen, _⟩ := evalBivS_isNormal hAne hAn
  have hqConst : qRes (evalBivS A n) (evalBivS [b0] n) =
      (evalZPolyInt b0 n : Rat) ^ (A.length - 1) := by
    have h1 : evalBivS [b0] n = [evalZPolyInt b0 n] := rfl
    rw [h1]
    have h2 : zPolyResultant (evalBivS A n) [evalZPolyInt b0 n] =
        polyIntPow (evalZPolyInt b0 n) (A.length - 1) := by
      unfold zPolyResultant
      rw [← hAnN]
      have hbn : zPolyNormalise [evalZPolyInt b0 n] = [evalZPolyInt b0 n] := by
        simp [zPolyNormalise, hb0n]
      rw [hbn]
      dsimp only
      cases hAc : evalBivS A n with
      | nil => rw [hAc] at hAlen; simp at hAlen; omega
      | cons _ us =>
        cases us with
        | nil => rw [hAc] at hAlen; simp at hAlen; omega
        | cons _ _ =>
          have hlen' : (evalBivS A n).length = A.length := hAlen
          rw [hAc] at hlen'
          dsimp only
          rw [hlen']
    rw [qRes_eq_zPolyResultant, h2, polyIntPow_eq_pow, Rat.intCast_pow]
  rw [hResEq, hqConst]
  simp only [List.length_singleton, Nat.sub_self, Rat.pow_zero, Rat.one_mul]
  have hhnR : (evalZPolyInt hP n : Rat) ≠ 0 := fun h => hhn (Rat.intCast_inj.mp h)
  have hpowNe : (evalZPolyInt hP n : Rat) ^ (A.length - 1 - 1) ≠ 0 := by
    induction (A.length - 1 - 1) with
    | zero => rw [Rat.pow_zero]; decide
    | succ t iht =>
      rw [Rat.pow_succ]; intro hm
      rcases Rat.mul_eq_zero.mp hm with h1 | h2
      · exact iht h1
      · exact hhnR h2
  have hf := hFinal n
  rw [← hf, Rat.mul_div_cancel hpowNe]

/-- Bivariate Sylvester matrix of `F, G ∈ ℤ[s][t]` over `ℚ[s]`, of size `(deg_t F + deg_t G)`. -/
private def bivSylvesterQMat (F G : BivZPoly) : Nat → Nat → FmpqPoly :=
  let m := F.length - 1
  let n := G.length - 1
  fun i j =>
    if i < n then
      if i ≤ j ∧ j ≤ i + m then zPolyToQ (F.getD (m - (j - i)) []) else []
    else
      let r := i - n
      if r ≤ j ∧ j ≤ r + n then zPolyToQ (G.getD (n - (j - r)) []) else []

private theorem bivSylvesterQMat_eval_int {F G : BivZPoly} {n : Int}
    (hF2 : 2 ≤ F.length) (hG2 : 2 ≤ G.length)
    (hFn : evalZPolyInt (F.getD (F.length - 1) []) n ≠ 0)
    (hGn : evalZPolyInt (G.getD (G.length - 1) []) n ≠ 0) :
    let m := F.length - 1
    let k := G.length - 1
    evalQPolyComplex (detPoly (m + k) (bivSylvesterQMat F G))
        (CComplex.ofReal (CReal.ofRat (n : Rat))) =
      CComplex.ofRat (qRes (evalBivS F n) (evalBivS G n)) := by
  intro m k
  have hFne : F ≠ [] := by cases F with | nil => simp at hF2 | cons _ _ => simp
  have hGne : G ≠ [] := by cases G with | nil => simp at hG2 | cons _ _ => simp
  obtain ⟨hFN, hFlen, _⟩ := evalBivS_isNormal hFne hFn
  obtain ⟨hGN, hGlen, _⟩ := evalBivS_isNormal hGne hGn
  have hqRes : qRes (evalBivS F n) (evalBivS G n) =
      qMatDet (sylvesterMat (evalBivS F n) (evalBivS G n)) := by
    unfold qRes; rw [← hFN, ← hGN]
    cases hFc : evalBivS F n with
    | nil => rw [hFc] at hFlen; simp at hFlen; omega
    | cons _ us =>
      cases us with
      | nil => rw [hFc] at hFlen; simp at hFlen; omega
      | cons _ _ =>
        cases hGc : evalBivS G n with
        | nil => rw [hGc] at hGlen; simp at hGlen; omega
        | cons _ vs =>
          cases vs with
          | nil => rw [hGc] at hGlen; simp at hGlen; omega
          | cons _ _ => rfl
  rw [hqRes, detPoly_evalC]
  unfold qMatDet
  have hrows : (sylvesterMat (evalBivS F n) (evalBivS G n)).rows = m + k := by
    unfold sylvesterMat; rw [← hFN, ← hGN]; dsimp only [FmpqMat.ofFn, m, k]; rw [hFlen, hGlen]
  rw [hrows, ← detC_ofRat]
  apply detC_congr
  intro i j hi hj
  have hget : (sylvesterMat (evalBivS F n) (evalBivS G n)).get i j =
      (if i < k then
        if i ≤ j ∧ j ≤ i + m then ((evalBivS F n).getD (m - (j - i)) 0 : Rat) else 0
      else
        let r := i - k
        if r ≤ j ∧ j ≤ r + k then ((evalBivS G n).getD (k - (j - r)) 0 : Rat) else 0) := by
    unfold sylvesterMat
    rw [← hFN, ← hGN]
    dsimp only
    rw [qMatOfFn_get _ _ _ (by omega) (by omega)]
    dsimp only [m, k]; rw [hFlen, hGlen]
  rw [hget]
  have hevZ : ∀ (L : BivZPoly) (idx : Nat),
      evalQPolyComplex (zPolyToQ (L.getD idx [])) (CComplex.ofReal (CReal.ofRat (n : Rat))) =
        CComplex.ofRat (((evalBivS L n).getD idx 0 : Int) : Rat) := by
    intro L idx
    rw [← evalZPolyComplex_eq_evalQPolyComplex, evalZPolyComplex_ofReal, ← evalZPolyCReal_eq_real]
    have h1 : evalZPolyCReal (L.getD idx []) (CReal.ofRat (n : Rat)) =
        CReal.ofRat (Rat.ofInt (evalZPolyInt (L.getD idx []) n)) := evalZPolyCReal_int _ n
    rw [h1]
    have h2 : evalZPolyInt (L.getD idx []) n = (evalBivS L n).getD idx 0 := by
      by_cases hidx : idx < L.length
      · rw [list_getD_lt hidx, list_getD_lt (by rw [evalBivS_length]; exact hidx)]
        simp [evalBivS, bivEvalSInt]
      · rw [list_getD_eq_zero_of_le (by omega),
          list_getD_eq_zero_of_le (by rw [evalBivS_length]; omega)]
        rfl
    rw [h2]; rfl
  unfold bivSylvesterQMat
  change evalQPolyComplex (if i < k then
      if i ≤ j ∧ j ≤ i + m then zPolyToQ (F.getD (m - (j - i)) []) else []
    else
      if i - k ≤ j ∧ j ≤ i - k + k then zPolyToQ (G.getD (k - (j - (i - k))) []) else []) _ = _
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte]
    by_cases hrg : i ≤ j ∧ j ≤ i + m
    · simp only [hrg.1, hrg.2, and_self, ↓reduceIte]; exact hevZ F (m - (j - i))
    · simp only [hrg, ↓reduceIte]; rfl
  · simp only [hik, ↓reduceIte]
    by_cases hrg : i - k ≤ j ∧ j ≤ i - k + k
    · simp only [hrg.1, hrg.2, and_self, ↓reduceIte]; exact hevZ G (k - (j - (i - k)))
    · simp only [hrg, ↓reduceIte]; rfl

private theorem cComplex_ofReal_add (a b : CReal) :
    CComplex.ofReal (a + b) = CComplex.ofReal a + CComplex.ofReal b := by
  unfold CComplex.ofReal
  change (a + b, (0 : CReal)) = (a + b, (0 : CReal) + (0 : CReal))
  congr 1; grind

private theorem cComplex_ofReal_mul (a b : CReal) :
    CComplex.ofReal (a * b) = CComplex.ofReal a * CComplex.ofReal b := by
  unfold CComplex.ofReal
  change (a * b, (0 : CReal)) = CComplex.cMul (a, (0 : CReal)) (b, (0 : CReal))
  unfold CComplex.cMul; congr 1 <;> grind

private theorem evalBivZPolyCReal_eq_cSum (K : BivZPoly) (s t : CReal) :
    CComplex.ofReal (evalBivZPolyCReal K s t) =
      cSum (fun u => CComplex.ofReal (evalZPolyCReal (K.getD u []) s * crealPow t u)) K.length := by
  induction K with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalBivZPolyCReal, List.length_cons]
    rw [cComplex_ofReal_add, cComplex_ofReal_mul, ih, cSum_mul_left]
    -- Split `cSum f (cs.length + 1) = f 0 + cSum (fun u => f (u + 1)) cs.length`
    have hshift : ∀ (f : Nat → CComplex) (n : Nat),
        cSum f (n + 1) = f 0 + cSum (fun u => f (u + 1)) n := by
      intro f n; induction n with
      | zero => simp only [cSum]; grind
      | succ m ihm =>
        change cSum f (m + 1) + f (m + 1) = f 0 + (cSum (fun u => f (u + 1)) m + f (m + 1))
        rw [ihm]; grind
    rw [hshift]
    congr 1
    · simp only [List.getD_cons_zero, crealPow_zero]; congr 1; grind
    · apply cSum_congr; intro u _
      rw [← cComplex_ofReal_mul]
      simp only [List.getD_cons_succ, crealPow_succ]
      congr 1; grind

private theorem cSum_zero_outside {r degL N : Nat} (f : Nat → CComplex)
    (hN : r + degL + 1 ≤ N)
    (hzero : ∀ j, j < N → ¬ (r ≤ j ∧ j ≤ r + degL) → f j = 0) :
    cSum f N = cSum (fun u => f (r + degL - u)) (degL + 1) := by
  have htrim : ∀ M, r + degL + 1 ≤ M → (∀ j, r + degL + 1 ≤ j → j < M → f j = 0) →
      cSum f M = cSum f (r + degL + 1) := by
    intro M hM hz; induction M with
    | zero => omega
    | succ M' ihM =>
      by_cases h1 : r + degL + 1 ≤ M'
      · rw [cSum, hz M' h1 (by omega), ihM h1 (fun j h2 h3 => hz j h2 (by omega))]
        exact CComplex.cAdd_zero _
      · have : M' + 1 = r + degL + 1 := by omega
        rw [this]
  rw [htrim N hN (fun j h1 h2 => hzero j h2 (by omega))]
  suffices ∀ w, w ≤ degL + 1 →
      cSum f (r + degL + 1 - w) + cSum (fun u => f (r + degL - u)) w = cSum f (r + degL + 1) by
    have h := this (degL + 1) (Nat.le_refl _)
    have hsub0 : r + degL + 1 - (degL + 1) = r := by omega
    rw [hsub0] at h
    have hpre0 : cSum f r = 0 := by
      rw [cSum_congr (g := fun _ => 0) (fun j hj => hzero j (by omega) (by omega)), cSum_zero]
    rw [hpre0] at h; grind
  intro w; induction w with
  | zero => intro _; simp only [Nat.sub_zero, cSum]; grind
  | succ u ihu =>
    intro hu
    have hstep : r + degL + 1 - u = (r + degL + 1 - (u + 1)) + 1 := by omega
    have hidx : r + degL + 1 - (u + 1) = r + degL - u := by omega
    have hprev := ihu (by omega)
    rw [hstep, cSum, hidx] at hprev
    rw [cSum, hidx]
    generalize cSum f (r + degL - u) = s1, f (r + degL - u) = s2,
      cSum (fun u => f (r + degL - u)) u = s3 at hprev ⊢
    rw [← hprev]
    cases s1; cases s2; cases s3
    apply Prod.ext <;> (change _ + (_ + _) = _ + _ + _; grind)

public theorem bivIsResultantT_nil_left (G : BivZPoly) : bivIsResultantT [] G [] := by
  intro n _ _; rfl

public theorem bivIsResultantT_nil_right (F : BivZPoly) : bivIsResultantT F [] [] := by
  intro n _ _
  change (0 : Int) = zPolyResultant (bivEvalSInt F n) []
  unfold zPolyResultant
  cases zPolyNormalise (bivEvalSInt F n) <;> rfl

public theorem bivIsResultantT_const_right {F : BivZPoly} {g0 Res : FmpzPoly}
    (hFne : F ≠ [])
    (hRes : ∀ n : Int, evalZPolyInt Res n = polyIntPow (evalZPolyInt g0 n) (F.length - 1)) :
    bivIsResultantT F [g0] Res := by
  intro n hFn hGn
  have hFn' : evalZPolyInt (F.getD (F.length - 1) []) n ≠ 0 := hFn.resolve_left hFne
  have hGn' : evalZPolyInt g0 n ≠ 0 := by
    have h := hGn.resolve_left (by simp); simpa using h
  obtain ⟨hFN, hFlen, _⟩ := evalBivS_isNormal hFne hFn'
  rw [hRes n]
  unfold zPolyResultant
  have hbNorm : zPolyNormalise (bivEvalSInt [g0] n) = [evalZPolyInt g0 n] := by
    simp [bivEvalSInt, zPolyNormalise, hGn']
  rw [← hFN, hbNorm]
  dsimp only
  cases hFc : evalBivS F n with
  | nil =>
    rw [hFc] at hFlen
    cases F with | nil => exact absurd rfl hFne | cons _ _ => simp at hFlen
  | cons a0 as =>
    cases as with
    | nil =>
      have h1 : F.length = 1 := by rw [← hFlen, hFc]; rfl
      rw [h1]; rfl
    | cons _ _ =>
      rw [hFc] at hFlen; rw [← hFlen]

public theorem bivIsResultantT_const_left {G : BivZPoly} {f0 Res : FmpzPoly}
    (hGne : G ≠ [])
    (hRes : ∀ n : Int, evalZPolyInt Res n = polyIntPow (evalZPolyInt f0 n) (G.length - 1)) :
    bivIsResultantT [f0] G Res := by
  intro n hFn hGn
  have hFn' : evalZPolyInt f0 n ≠ 0 := by
    have h := hFn.resolve_left (by simp); simpa using h
  have hGn' : evalZPolyInt (G.getD (G.length - 1) []) n ≠ 0 := hGn.resolve_left hGne
  obtain ⟨hGN, hGlen, _⟩ := evalBivS_isNormal hGne hGn'
  rw [hRes n]
  unfold zPolyResultant
  have haNorm : zPolyNormalise (bivEvalSInt [f0] n) = [evalZPolyInt f0 n] := by
    simp [bivEvalSInt, zPolyNormalise, hFn']
  rw [haNorm, ← hGN]
  dsimp only
  cases hGc : evalBivS G n with
  | nil =>
    rw [hGc] at hGlen
    cases G with | nil => exact absurd rfl hGne | cons _ _ => simp at hGlen
  | cons b0 bs =>
    cases bs with
    | nil =>
      have h1 : G.length = 1 := by rw [← hGlen, hGc]; rfl
      rw [h1]; rfl
    | cons _ _ =>
      rw [hGc] at hGlen; rw [← hGlen]

/-- **Exact Collins–Brown Subresultant Resultant & Projection Theorem:**
If `Res ∈ ℤ[s]` agrees with `zPolyResultant (F(n, ·)) (G(n, ·))` away from a nonzero polynomial
`Bad ∈ ℤ[s]`, then `Res` satisfies BOTH `bivIsResultantT F G Res` (exact Sylvester resultant at
every integer `n` with nonvanishing leading `t`-coeffs) AND vanishes at every common real root! -/
public theorem biv_subres_exact_and_vanishes {F G : BivZPoly} {Res Bad : FmpzPoly}
    (hF2 : 2 ≤ F.length) (hG2 : 2 ≤ G.length)
    (hBadN : zPolyIsNormal Bad) (hBadNe : Bad ≠ [])
    (hAgree : ∀ n : Int, evalZPolyInt Bad n ≠ 0 →
      evalZPolyInt (F.getD (F.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (G.getD (G.length - 1) []) n ≠ 0 ∧
      (evalZPolyInt Res n : Rat) = (zPolyResultant (evalBivS F n) (evalBivS G n) : Rat)) :
    bivIsResultantT F G Res ∧
    (∀ s t : CReal, evalBivZPolyCReal F s t = (0 : CReal) →
      evalBivZPolyCReal G s t = (0 : CReal) → evalZPolyCReal Res s = (0 : CReal)) := by
  let m := F.length - 1
  let k := G.length - 1
  let S : FmpqPoly := detPoly (m + k) (bivSylvesterQMat F G)
  let D : FmpqPoly := qPolySub (zPolyToQ Res) S
  let P : FmpqPoly := qPolyMul (zPolyToQ Bad) D
  have hPzero : ∀ x : CReal, evalQPolyReal P x = (0 : CReal) := by
    let pReal : List CReal := P.map CReal.ofRat
    let pts : List CReal := polyMapRange pReal.length fun j => CReal.ofRat ((j + 1 : Nat) : Rat)
    have hroots : ∀ r ∈ pts, evalRealPoly pReal r = (0 : CReal) := by
      intro r hr
      obtain ⟨j, _, rfl⟩ := biv_mem_polyMapRange pReal.length _ hr
      let n : Int := Int.ofNat (j + 1)
      have hcast : ((j + 1 : Nat) : Rat) = Rat.ofInt n := by
        dsimp only [n]
        change ((j + 1 : Nat) : Rat) = (((j + 1 : Nat) : Int) : Rat)
        rw [Rat.intCast_natCast]
      rw [hcast]
      change evalQPolyReal P (CReal.ofRat (Rat.ofInt n)) = (0 : CReal)
      have hC : evalQPolyComplex P
          (CComplex.ofReal (CReal.ofRat (Rat.ofInt n))) = (0 : CComplex) := by
        dsimp only [P, D]
        rw [evalQPolyComplex_mul, evalQPolyComplex_sub,
          ← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyComplex_eq_evalQPolyComplex,
          evalZPolyComplex_ofReal, evalZPolyComplex_ofReal,
          ← evalZPolyCReal_eq_real, ← evalZPolyCReal_eq_real,
          evalZPolyCReal_int, evalZPolyCReal_int]
        by_cases hb : evalZPolyInt Bad n = 0
        · rw [hb]
          have h0 : CComplex.ofReal (CReal.ofRat (Rat.ofInt 0)) = (0 : CComplex) := rfl
          rw [h0]; grind
        · obtain ⟨hFn, hGn, hEq⟩ := hAgree n hb
          rw [← qRes_eq_zPolyResultant] at hEq
          have hS := bivSylvesterQMat_eval_int hF2 hG2 hFn hGn
          dsimp only [S]
          have hnRat : Rat.ofInt n = (n : Rat) := rfl
          rw [hnRat, hS, ← hEq]
          have hcast1 : CComplex.ofReal (CReal.ofRat (Rat.ofInt (evalZPolyInt Res n))) =
              CComplex.ofRat (evalZPolyInt Res n : Rat) := rfl
          rw [hcast1]; grind
      have hf := congrArg Prod.fst hC
      rw [evalQPolyComplex_ofReal] at hf
      exact hf
    have hall0 : ∀ c ∈ pReal, c = (0 : CReal) :=
      evalRealPoly_eq_zero_of_too_many_roots pReal pts (biv_pairwiseNe_natRange pReal.length)
        (by rw [biv_polyMapRange_length]; exact Nat.le_refl _) hroots
    intro x
    exact biv_evalRealPoly_eq_zero_of_all_zero hall0 x
  have hPnil : P = [] := by
    have hnormP : qPolyIsNormal P := qPolyIsNormal_mul _ _
    rw [hnormP]
    exact qPolyNormalise_eq_of_getD (p := P) (q := [])
      (qPoly_getD_eq_of_eval_real (p := P) (q := []) (fun x => by rw [hPzero x]; rfl))
  have hBadQNe : qPolyNormalise (zPolyToQ Bad) ≠ [] := by
    rw [zPolyToQ_normalise, ← hBadN]
    intro h0; exact hBadNe (zPolyToQ_inj h0)
  have hDnil : D = [] := by
    have hnormD : qPolyIsNormal D := qPolyIsNormal_sub _ _
    rcases (biv_qPolyMul_eq_zero_iff (zPolyToQ Bad) D).mp hPnil with h1 | h2
    · exact absurd h1 hBadQNe
    · rw [hnormD]; exact h2
  have hResEqS : ∀ s : CReal, evalZPolyCReal Res s = evalQPolyReal S s := by
    intro s
    have hsub := evalQPolyComplex_sub (zPolyToQ Res) S (CComplex.ofReal s)
    change evalQPolyComplex D (CComplex.ofReal s) = _ at hsub
    rw [hDnil, evalQPolyComplex_nil, ← evalZPolyComplex_eq_evalQPolyComplex,
      evalZPolyComplex_ofReal, evalQPolyComplex_ofReal] at hsub
    have hf := congrArg Prod.fst hsub
    change (0 : CReal) = evalZPolyReal Res s - evalQPolyReal S s at hf
    rw [evalZPolyCReal_eq_real]; grind
  constructor
  · intro n hFn hGn
    have hFne : F ≠ [] := by cases F with | nil => simp at hF2 | cons _ _ => simp
    have hGne : G ≠ [] := by cases G with | nil => simp at hG2 | cons _ _ => simp
    have hFn' := hFn.resolve_left hFne
    have hGn' := hGn.resolve_left hGne
    have hS := bivSylvesterQMat_eval_int hF2 hG2 hFn' hGn'
    have hEqC := hResEqS (CReal.ofRat (Rat.ofInt n))
    rw [evalZPolyCReal_int] at hEqC
    have hSfst := congrArg Prod.fst hS
    rw [evalQPolyComplex_ofReal] at hSfst
    have hnRat : (n : Rat) = Rat.ofInt n := rfl
    rw [hnRat] at hSfst
    change evalQPolyReal S (CReal.ofRat (Rat.ofInt n)) =
      CReal.ofRat (qRes (evalBivS F n) (evalBivS G n)) at hSfst
    rw [hSfst] at hEqC
    have hRat := CReal.ofRat_inj.mp hEqC
    rw [qRes_eq_zPolyResultant] at hRat
    exact Rat.intCast_inj.mp hRat
  · intro s t hFs hGs
    rw [hResEqS s]
    let M : Nat → Nat → CComplex := fun i j =>
      evalQPolyComplex (bivSylvesterQMat F G i j) (CComplex.ofReal s)
    let v : Nat → CComplex := fun j => CComplex.ofReal (crealPow t (m + k - 1 - j))
    have hdet0 : detC (m + k) M = (0 : CComplex) := by
      apply detC_eq_zero_of_mulVec_eq_zero (v := v)
      · intro i hi
        have hrowBiv : ∀ (L : BivZPoly) (degL r : Nat), L.length = degL + 1 → r + degL < m + k →
            cSum (fun j =>
              (if r ≤ j ∧ j ≤ r + degL then
                evalQPolyComplex (zPolyToQ (L.getD (degL - (j - r)) [])) (CComplex.ofReal s)
              else 0) * v j) (m + k) =
            CComplex.ofReal (crealPow t (m + k - 1 - (r + degL)) * evalBivZPolyCReal L s t) := by
          intro L degL r hLlen hrdeg
          rw [cSum_zero_outside (r := r) (degL := degL) _ (by omega)
            (fun j _ hnot => by simp only [hnot, ↓reduceIte]; grind)]
          rw [cComplex_ofReal_mul, evalBivZPolyCReal_eq_cSum L s t, hLlen, cSum_mul_left]
          apply cSum_congr; intro u hu
          have hrg : r ≤ r + degL - u ∧ r + degL - u ≤ r + degL := by omega
          simp only [hrg.1, hrg.2, and_self, ↓reduceIte]
          have hidx1 : degL - (r + degL - u - r) = u := by omega
          rw [hidx1, ← evalZPolyComplex_eq_evalQPolyComplex, evalZPolyComplex_ofReal,
            ← evalZPolyCReal_eq_real]
          dsimp only [v]
          rw [← cComplex_ofReal_mul, ← cComplex_ofReal_mul]
          congr 1
          have hexp : m + k - 1 - (r + degL - u) = (m + k - 1 - (r + degL)) + u := by omega
          rw [hexp, crealPow_add]
          generalize evalZPolyCReal (L.getD u []) s = a1, crealPow t (m + k - 1 - (r + degL)) = a2,
            crealPow t u = a3
          grind
        have hMval : ∀ j, M i j =
            if i < k then
              if i ≤ j ∧ j ≤ i + m then
                evalQPolyComplex (zPolyToQ (F.getD (m - (j - i)) [])) (CComplex.ofReal s)
              else 0
            else
              if i - k ≤ j ∧ j ≤ i - k + k then
                evalQPolyComplex (zPolyToQ (G.getD (k - (j - (i - k))) [])) (CComplex.ofReal s)
              else 0 := by
          intro j; dsimp only [M, bivSylvesterQMat, m, k]
          split
          · split <;> rfl
          · split <;> rfl
        rw [cSum_congr (fun j _ => by rw [hMval j])]
        by_cases hik : i < k
        · simp only [hik, ↓reduceIte]
          rw [hrowBiv F m i (by dsimp only [m]; omega) (by dsimp only [m, k]; omega), hFs]
          have h0 : CComplex.ofReal (crealPow t (m + k - 1 - (i + m)) * (0 : CReal)) =
              (0 : CComplex) := by unfold CComplex.ofReal; congr 1; grind
          exact h0
        · simp only [hik, ↓reduceIte]
          rw [hrowBiv G k (i - k) (by dsimp only [k]; omega) (by dsimp only [m, k]; omega), hGs]
          have h0 : CComplex.ofReal (crealPow t (m + k - 1 - (i - k + k)) * (0 : CReal)) =
              (0 : CComplex) := by unfold CComplex.ofReal; congr 1; grind
          exact h0
      · refine ⟨m + k - 1, by dsimp only [m, k]; omega, ?_⟩
        dsimp only [v]
        rw [Nat.sub_self, crealPow_zero]
        intro h0
        have hf := congrArg Prod.fst h0
        change (1 : CReal) = (0 : CReal) at hf
        exact CReal.one_ne_zero hf
    have hSev := detPoly_evalC (m + k) (bivSylvesterQMat F G) (CComplex.ofReal s)
    change evalQPolyComplex S (CComplex.ofReal s) = detC (m + k) M at hSev
    rw [hdet0, evalQPolyComplex_ofReal] at hSev
    exact congrArg Prod.fst hSev

public theorem biv_subres_vanishes_at_common_root {F G : BivZPoly} {Res Bad : FmpzPoly}
    (hF2 : 2 ≤ F.length) (hG2 : 2 ≤ G.length)
    (hBadN : zPolyIsNormal Bad) (hBadNe : Bad ≠ [])
    (hAgree : ∀ n : Int, evalZPolyInt Bad n ≠ 0 →
      evalZPolyInt (F.getD (F.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (G.getD (G.length - 1) []) n ≠ 0 ∧
      (evalZPolyInt Res n : Rat) = (zPolyResultant (evalBivS F n) (evalBivS G n) : Rat)) :
    ∀ s t : CReal, evalBivZPolyCReal F s t = (0 : CReal) →
      evalBivZPolyCReal G s t = (0 : CReal) → evalZPolyCReal Res s = (0 : CReal) :=
  (biv_subres_exact_and_vanishes hF2 hG2 hBadN hBadNe hAgree).2

/-! ## 6. `#assert_std3` Verification Guards -/

#assert_std3 evalZPolyCReal_nil
#assert_std3 evalZPolyCReal_one
#assert_std3 evalZPolyCReal_singleton
#assert_std3 evalZPolyCReal_normalise
#assert_std3 evalZPolyCReal_neg
#assert_std3 evalZPolyCReal_add
#assert_std3 evalZPolyCReal_sub
#assert_std3 evalZPolyCReal_scale
#assert_std3 evalZPolyCReal_mul
#assert_std3 evalZPolyCReal_int
#assert_std3 crealPow_zero
#assert_std3 crealPow_succ
#assert_std3 crealPow_add
#assert_std3 crealPow_mul
#assert_std3 crealPow_ofRat_int
#assert_std3 crealPow_zero_pos
#assert_std3 evalBivZPolyCReal_nil
#assert_std3 evalBivZPolyCReal_append
#assert_std3 evalBivZPolyCReal_snoc
#assert_std3 evalBivZPolyCReal_scale_s
#assert_std3 evalBivZPolyCReal_eq_zero_of_all_zero
#assert_std3 bivIsNormal_nil
#assert_std3 bivNormalise_nil
#assert_std3 bivIsNormal_of_take_last
#assert_std3 bivIsNormal_last_ne_nil
#assert_std3 bivNormalise_of_take_zero
#assert_std3 bivNormalise_isNormal
#assert_std3 bivNormalise_idemp_of_isNormal
#assert_std3 bivNormalise_length_le
#assert_std3 bivNormalise_length_lt_of_last_nil
#assert_std3 evalBivZPolyCReal_normalise
#assert_std3 zPolyDivides_refl
#assert_std3 zPolyDivides_zero
#assert_std3 zPolyDivides_one
#assert_std3 zPolyDivides_trans
#assert_std3 zPolyDivides_root
#assert_std3 zPolyIsGcd_root_dvd
#assert_std3 bivIsContentS_nil
#assert_std3 bivIsContentS_one_of_prefix
#assert_std3 bivIsContentS_of_prefix
#assert_std3 bivIsPrimitiveS_of_divexact
#assert_std3 bivDerivT_of_length_le_one
#assert_std3 bivDerivTAux_length
#assert_std3 bivDerivTAux_getElem
#assert_std3 bivDerivT_eq_of_entries
#assert_std3 bivMaxDegS_take_step
#assert_std3 bivMaxDegS_ge
#assert_std3 biv_eval_t_rat_term
#assert_std3 biv_eval_s_rat_horner_step
#assert_std3 biv_eval_s_rat_scale_extra
#assert_std3 evalZPolyCReal_of_biv_eval_s
#assert_std3 zPolyMul_ne_nil_of_normal
#assert_std3 bivIsNormal_map_mul_nonzero
#assert_std3 bivPseudoRem_elim_eval
#assert_std3 bivPseudoRem_quot_step_mul
#assert_std3 bivPseudoRem_quot_step_elim
#assert_std3 evalBivS_length
#assert_std3 evalBivS_isNormal
#assert_std3 evalZPolyCReal_evalBivS
#assert_std3 evalBivS_pseudoRem
#assert_std3 evalZPolyInt_mul
#assert_std3 evalZPolyInt_neg
#assert_std3 evalZPolyInt_one
#assert_std3 evalZPolyInt_nil
#assert_std3 biv_subres_init_inv
#assert_std3 biv_subres_div_step
#assert_std3 biv_subres_step_inv
#assert_std3 biv_subres_zero_eq
#assert_std3 biv_subres_final_eq
#assert_std3 bivIsResultantT_nil_left
#assert_std3 bivIsResultantT_nil_right
#assert_std3 bivIsResultantT_const_right
#assert_std3 bivIsResultantT_const_left
#assert_std3 biv_subres_exact_and_vanishes
#assert_std3 biv_subres_vanishes_at_common_root

end LeanQbe.T.Examples.BRep.Proofs
