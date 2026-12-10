/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Algebraic Foundations for `fmpz_poly`: Modular GCD, Cyclotomics, Resultant & Newton–Girard

Zero-Mathlib, `<= std3`, `0`-`sorry` proofs extending `Flint/Proofs/FmpzPolyMath.lean`:
1. Euclidean `Q[x]` GCD/Bézout & check-the-witness modular GCD (`zPolyIsGcd_of_modular_witness`).
2. Monic division & cyclotomic polynomial family existence (`cyclotomicPhi_family`,
   `cyclotomicPhi_mul_rad`, `cyclotomicPhi_deg_le`).
3. Sylvester resultant identities (`qRes_*`, `subresultant_step_inv`).
4. Pure-integer Newton–Girard power sums, companion-matrix `charpoly`/Cayley–Hamilton,
   integer-matrix `charpoly` integrality, `mulmod_monic` matrix evaluation, & composed-pow /
   composed-op root preservation linking to `QqbarNewtonMath`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

public section

/-- Exact Euclidean division step in `Q[x]` (`b ≠ []`, normalized). -/
private def qPolyDivModAux (b : FmpqPoly) : Nat → FmpqPoly → FmpqPoly → FmpqPoly × FmpqPoly
  | 0, q, r => (qPolyNormalise q, qPolyNormalise r)
  | fuel + 1, q, r =>
    let r' := qPolyNormalise r
    if r'.length < b.length then (qPolyNormalise q, r')
    else
      let shift := r'.length - b.length
      let c := qPolyLead r' / qPolyLead b
      let term : FmpqPoly := List.replicate shift 0 ++ [c]
      let q' := qPolyAdd q term
      let r'' := qPolySub r' (qPolyMul term b)
      qPolyDivModAux b fuel q' r''

/-- Exact Euclidean division `(q, r)` of `a` by normalized nonzero `b` in `Q[x]`. -/
def qPolyDivMod (a b : FmpqPoly) : FmpqPoly × FmpqPoly :=
  let a' := qPolyNormalise a
  qPolyDivModAux (qPolyNormalise b) (a'.length + 1) [] a'

private theorem qPoly_eval_add (a b : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyAdd a b) z = evalQPolyComplex a z + evalQPolyComplex b z :=
  evalQPolyComplex_add a b z

private theorem qPoly_eval_sub (a b : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolySub a b) z = evalQPolyComplex a z - evalQPolyComplex b z :=
  evalQPolyComplex_sub a b z

private theorem qPoly_eval_mul (a b : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyMul a b) z = evalQPolyComplex a z * evalQPolyComplex b z :=
  evalQPolyComplex_mul a b z

private theorem qPoly_eval_scale (c : Rat) (p : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyScale c p) z = CComplex.ofRat c * evalQPolyComplex p z :=
  evalQPolyComplex_scale c p z

private theorem qPolyNormalise_getD_pub (p : FmpqPoly) (i : Nat) :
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

private theorem qPolyIsNormal_last_ne_zero {p : FmpqPoly} (hn : qPolyIsNormal p) (hne : p ≠ []) :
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

private theorem qPolyNormalise_idemp_pub (p : FmpqPoly) :
    qPolyNormalise (qPolyNormalise p) = qPolyNormalise p :=
  qPolyNormalise_eq_of_getD (qPolyNormalise_getD_pub p)

private theorem qPoly_eq_of_normal_eval {p q : FmpqPoly} (hp : qPolyIsNormal p)
    (hq : qPolyIsNormal q) (h : ∀ z : CComplex, evalQPolyComplex p z = evalQPolyComplex q z) :
    p = q := by
  have := qPoly_normalise_eq_of_eval_complex h
  rwa [← hp, ← hq] at this

private theorem qPolyAdd_getD_pub (a b : FmpqPoly) (i : Nat) :
    (qPolyAdd a b).getD i 0 = a.getD i 0 + b.getD i 0 :=
  qPolyAdd_getD a b i

private theorem qPolyMulRaw_getD_pub (a b : FmpqPoly) (k : Nat) :
    (qPolyMulRaw a b).getD k 0 = polyRatSum (fun i => a.getD i 0 * b.getD (k - i) 0) (k + 1) := by
  induction a generalizing k with
  | nil =>
    simp only [qPolyMulRaw, List.getD_nil]
    symm; rw [polyRatSum_congr (g := fun _ => 0) (fun i _ => by simp), polyRatSum_zero]
  | cons x xs ih =>
    simp only [qPolyMulRaw]
    have hadd : ∀ u v : FmpqPoly, (qPolyAddRaw u v).getD k 0 = u.getD k 0 + v.getD k 0 := by
      intro u v; rw [← qPolyNormalise_getD_pub]; exact qPolyAdd_getD u v k
    rw [hadd]
    have hmap : ∀ (l : FmpqPoly) (m : Nat), (l.map (x * ·)).getD m 0 = x * l.getD m 0 := by
      intro l; induction l with
      | nil => intro m; simp
      | cons y ys ihy =>
        intro m; cases m with | zero => simp | succ j => simpa using ihy j
    rw [hmap]
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, Nat.sub_zero, polyRatSum]
      change x * b.getD 0 0 + 0 = 0 + x * b.getD 0 0; grind
    | succ j =>
      simp only [List.getD_cons_succ, ih j]
      have hshift : ∀ (f : Nat → Rat) (n : Nat),
          f 0 + polyRatSum (fun i => f (i + 1)) n = polyRatSum f (n + 1) := by
        intro f n; induction n with
        | zero => simp only [polyRatSum]; grind
        | succ t iht =>
          change f 0 + (polyRatSum (fun i => f (i + 1)) t + f (t + 1)) =
            polyRatSum f (t + 1) + f (t + 1)
          rw [← iht]; grind
      rw [← hshift (fun i => (x :: xs).getD i 0 * b.getD (j + 1 - i) 0) (j + 1)]
      congr 1; apply polyRatSum_congr; intro i _
      simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]

private theorem qPolySub_getD_pub (a b : FmpqPoly) (k : Nat) :
    (qPolySub a b).getD k 0 = a.getD k 0 - b.getD k 0 := by
  unfold qPolySub qPolyNeg; rw [qPolyAdd_getD, qPolyNormalise_getD_pub]
  have hneg : (b.map (- ·)).getD k 0 = -(b.getD k 0) := by
    induction b generalizing k with
    | nil => simp
    | cons y ys ih => cases k with | zero => simp | succ j => simpa using ih j
  rw [hneg]; grind

theorem qPolyDivMod_spec {a b : FmpqPoly} (hb : qPolyNormalise b ≠ []) :
    let res := qPolyDivMod a b
    qPolyDivremSpec res.1 res.2 a b := by
  let b' := qPolyNormalise b
  have hbnorm : qPolyIsNormal b' := (qPolyNormalise_idemp_pub b).symm
  have hlb_ne : qPolyLead b' ≠ 0 := by
    unfold qPolyLead; rw [← hbnorm, polyLastD_eq_getD b' 0 hb]
    exact qPolyIsNormal_last_ne_zero hbnorm hb
  have hloop : ∀ (fuel : Nat) (q r : FmpqPoly),
      (qPolyNormalise r).length ≤ fuel →
      qPolyNormalise a = qPolyAdd (qPolyMul q b') r →
      qPolyDivremSpec (qPolyDivModAux b' fuel q r).1 (qPolyDivModAux b' fuel q r).2 a b := by
    intro fuel
    induction fuel with
    | zero =>
      intro q r hlen heq
      have hr0 : qPolyNormalise r = [] := by
        cases h : qPolyNormalise r with
        | nil => rfl
        | cons _ _ => rw [h] at hlen; simp at hlen
      simp only [qPolyDivModAux]
      refine ⟨hb, (qPolyNormalise_idemp_pub _).symm, (qPolyNormalise_idemp_pub _).symm,
        Or.inl hr0, ?_⟩
      rw [heq]; exact qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm
        (qPolyNormalise_idemp_pub _).symm fun z => by
          dsimp only [b']
          simp only [qPoly_eval_add, qPoly_eval_mul, evalQPolyComplex_normalise]
    | succ f ih =>
      intro q r hlen heq
      simp only [qPolyDivModAux]
      split
      · rename_i hlt
        refine ⟨hb, (qPolyNormalise_idemp_pub _).symm, (qPolyNormalise_idemp_pub _).symm,
          Or.inr hlt, ?_⟩
        rw [heq]; exact qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm
          (qPolyNormalise_idemp_pub _).symm fun z => by
            dsimp only [b']
            simp only [qPoly_eval_add, qPoly_eval_mul, evalQPolyComplex_normalise]
      · rename_i hlt
        have hr'ne : qPolyNormalise r ≠ [] := fun h0 => by
          have hbpos : 1 ≤ b'.length := by
            cases h' : b' with | nil => exact absurd h' hb | cons _ _ => simp
          have h0l : (qPolyNormalise r).length = 0 := by rw [h0]; rfl
          omega
        let shift := (qPolyNormalise r).length - b'.length
        let c := qPolyLead (qPolyNormalise r) / qPolyLead b'
        let term : FmpqPoly := List.replicate shift 0 ++ [c]
        let r'' := qPolySub (qPolyNormalise r) (qPolyMul term b')
        have htop_zero : ∀ k, (qPolyNormalise r).length - 1 ≤ k → r''.getD k 0 = 0 := by
          intro k hk
          dsimp only [r'']; rw [qPolySub_getD_pub]
          have hmul_get : (qPolyMul term b').getD k 0 =
              polyRatSum (fun i => term.getD i 0 * b'.getD (k - i) 0) (k + 1) := by
            unfold qPolyMul; rw [qPolyNormalise_getD_pub, qPolyMulRaw_getD_pub]
          rw [hmul_get]
          have hterm_get : ∀ i, term.getD i 0 = if i = shift then c else 0 := fun i => by
            dsimp only [term]
            by_cases hi : i < shift
            · have hne : i ≠ shift := by omega
              simp only [hne, ↓reduceIte]
              rw [list_getD_lt (by simp; omega), List.getElem_append_left (by simp; omega),
                List.getElem_replicate]
            · by_cases he : i = shift
              · subst he; simp only [↓reduceIte]
                rw [list_getD_lt (by simp), List.getElem_append_right (by simp)]; simp
              · simp only [he, ↓reduceIte]
                rw [list_getD_eq_zero_of_le (by simp; omega)]
          have hmul_k : polyRatSum (fun i => term.getD i 0 * b'.getD (k - i) 0) (k + 1) =
              if shift ≤ k then c * b'.getD (k - shift) 0 else 0 := by
            by_cases hs : shift ≤ k
            · simp only [hs, ↓reduceIte]
              rw [polyRatSum_single (fun i => term.getD i 0 * b'.getD (k - i) 0) (idx := shift)
                (by omega) (fun i _ hne => by rw [hterm_get i]; simp [hne])]
              rw [hterm_get shift]; simp
            · simp only [hs, ↓reduceIte]
              rw [polyRatSum_congr (g := fun _ => 0) (fun i hi => by
                rw [hterm_get i]; simp [show i ≠ shift by omega]), polyRatSum_zero]
          rw [hmul_k]
          have hbpos : 1 ≤ b'.length := by
            cases h' : b' with | nil => exact absurd h' hb | cons _ _ => simp
          have hs_le : shift ≤ k := by omega
          simp only [hs_le, ↓reduceIte]
          by_cases hkeq : k = (qPolyNormalise r).length - 1
          · subst hkeq
            have hsub_eq : (qPolyNormalise r).length - 1 - shift = b'.length - 1 := by omega
            rw [hsub_eq]
            have hlr : (qPolyNormalise r).getD ((qPolyNormalise r).length - 1) 0 =
                qPolyLead (qPolyNormalise r) := by
              unfold qPolyLead
              rw [qPolyNormalise_idemp_pub, polyLastD_eq_getD (qPolyNormalise r) 0 hr'ne]
            have hlb : b'.getD (b'.length - 1) 0 = qPolyLead b' := by
              unfold qPolyLead; rw [← hbnorm, polyLastD_eq_getD b' 0 hb]
            rw [hlr, hlb]; dsimp only [c]; rw [Rat.div_mul_cancel hlb_ne]; grind
          · rw [list_getD_eq_zero_of_le (by omega), list_getD_eq_zero_of_le (by omega)]; grind
        have hr''len : (qPolyNormalise r'').length ≤ f := by
          have hr'pos : 1 ≤ (qPolyNormalise r).length := by
            cases h' : qPolyNormalise r with | nil => exact absurd h' hr'ne | cons _ _ => simp
          by_cases hr''0 : qPolyNormalise r'' = []
          · rw [hr''0]; simp
          · have hlt' : (qPolyNormalise r'').length ≤ (qPolyNormalise r).length - 1 :=
              Classical.byContradiction fun hgt => by
                have hl := qPolyIsNormal_last_ne_zero (qPolyNormalise_idemp_pub r'').symm hr''0
                rw [qPolyNormalise_getD_pub] at hl
                exact hl (htop_zero _ (by omega))
            omega
        apply ih (qPolyAdd q term) r'' hr''len
        rw [heq]
        exact qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm
          (qPolyNormalise_idemp_pub _).symm fun z => by
            dsimp only [r'']
            simp only [qPoly_eval_add, qPoly_eval_mul, qPoly_eval_sub,
              evalQPolyComplex_normalise]; grind
  exact hloop ((qPolyNormalise a).length + 1) [] (qPolyNormalise a) (by
    rw [qPolyNormalise_idemp_pub]; omega) (by
      exact qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm
        (qPolyNormalise_idemp_pub _).symm fun z => by
          simp only [qPoly_eval_add, qPoly_eval_mul, evalQPolyComplex_normalise]
          change _ = 0 * _ + _; grind)

/-- Extended Euclidean algorithm in `Q[x]` returning `(g, s, t)` with `g` monic (or `[]`) and
`s * a + t * b = g`. -/
private def qPolyXgcdAux : Nat → FmpqPoly → FmpqPoly →
    FmpqPoly × FmpqPoly × FmpqPoly
  | 0, a, _ =>
    let a' := qPolyNormalise a
    if a' = [] then ([], [], [])
    else (qPolyMakeMonic a', [1 / qPolyLead a'], [])
  | fuel + 1, a, b =>
    let b' := qPolyNormalise b
    if b' = [] then
      let a' := qPolyNormalise a
      if a' = [] then ([], [], [])
      else (qPolyMakeMonic a', [1 / qPolyLead a'], [])
    else
      let qr := qPolyDivMod a b'
      let rec_res := qPolyXgcdAux fuel b' qr.2
      let g := rec_res.1
      let s1 := rec_res.2.1
      let t1 := rec_res.2.2
      (g, t1, qPolySub s1 (qPolyMul t1 qr.1))

def qPolyXgcdRef (a b : FmpqPoly) : FmpqPoly × FmpqPoly × FmpqPoly :=
  qPolyXgcdAux ((qPolyNormalise b).length + 1) a b

theorem qPolyDivides_trans {a b c : FmpqPoly} (h1 : qPolyDivides a b) (h2 : qPolyDivides b c) :
    qPolyDivides a c := by
  obtain ⟨q1, hq1⟩ := h1; obtain ⟨q2, hq2⟩ := h2
  refine ⟨qPolyMul q2 q1, ?_⟩
  rw [hq2]
  have := qPoly_normalise_eq_of_eval_complex (p := qPolyMul q2 b)
    (q := qPolyMul (qPolyMul q2 q1) a) fun z => by
      have he := congrArg (fun p => evalQPolyComplex p z) hq1
      rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at he
      simp only [evalQPolyComplex_mul, he]; grind
  simpa [qPolyMul, qPolyNormalise_idemp_pub] using this

theorem qPolyDivides_add {d a b : FmpqPoly} (h1 : qPolyDivides d a) (h2 : qPolyDivides d b) :
    qPolyDivides d (qPolyAdd a b) := by
  obtain ⟨q1, hq1⟩ := h1; obtain ⟨q2, hq2⟩ := h2
  refine ⟨qPolyAdd q1 q2, ?_⟩
  have := qPoly_normalise_eq_of_eval_complex (p := qPolyAdd a b)
    (q := qPolyMul (qPolyAdd q1 q2) d) fun z => by
      have e1 := congrArg (fun p => evalQPolyComplex p z) hq1
      have e2 := congrArg (fun p => evalQPolyComplex p z) hq2
      rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at e1 e2
      simp only [evalQPolyComplex_add, evalQPolyComplex_mul, e1, e2]; grind
  simpa [qPolyMul, qPolyNormalise_idemp_pub] using this

theorem qPolyDivides_sub {d a b : FmpqPoly} (h1 : qPolyDivides d a) (h2 : qPolyDivides d b) :
    qPolyDivides d (qPolySub a b) := by
  obtain ⟨q1, hq1⟩ := h1; obtain ⟨q2, hq2⟩ := h2
  refine ⟨qPolySub q1 q2, ?_⟩
  have := qPoly_normalise_eq_of_eval_complex (p := qPolySub a b)
    (q := qPolyMul (qPolySub q1 q2) d) fun z => by
      have e1 := congrArg (fun p => evalQPolyComplex p z) hq1
      have e2 := congrArg (fun p => evalQPolyComplex p z) hq2
      rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at e1 e2
      simp only [evalQPolyComplex_sub, evalQPolyComplex_mul, e1, e2]; grind
  simpa [qPolyMul, qPolyNormalise_idemp_pub] using this

theorem qPolyDivides_mul_left {d a : FmpqPoly} (b : FmpqPoly) (h : qPolyDivides d a) :
    qPolyDivides d (qPolyMul b a) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨qPolyMul b q, ?_⟩
  have := qPoly_normalise_eq_of_eval_complex (p := qPolyMul b a)
    (q := qPolyMul (qPolyMul b q) d) fun z => by
      have e1 := congrArg (fun p => evalQPolyComplex p z) hq
      rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at e1
      simp only [evalQPolyComplex_mul, e1]; grind
  simpa [qPolyMul, qPolyNormalise_idemp_pub] using this

private theorem qPolyMakeMonic_isMonic {a : FmpqPoly} (ha : qPolyNormalise a ≠ []) :
    qPolyIsMonic (qPolyMakeMonic a) ∧
    qPolyMul [qPolyLead a] (qPolyMakeMonic a) = qPolyNormalise a ∧
    qPolyMul [1 / qPolyLead a] a = qPolyMakeMonic a := by
  let a' := qPolyNormalise a
  have hnorm : qPolyIsNormal a' := (qPolyNormalise_idemp_pub a).symm
  have hla : qPolyLead a' ≠ 0 := by
    unfold qPolyLead; rw [← hnorm, polyLastD_eq_getD a' 0 ha]
    exact qPolyIsNormal_last_ne_zero hnorm ha
  have hlaEq : qPolyLead a = qPolyLead a' := by unfold qPolyLead; rw [qPolyNormalise_idemp_pub]
  have hmk : qPolyMakeMonic a = qPolyScale (1 / qPolyLead a') a' := by
    unfold qPolyMakeMonic; dsimp only [a']
    cases h : qPolyNormalise a with
    | nil => exact absurd h ha
    | cons _ _ => rfl
  have hmul1 : qPolyMul [qPolyLead a] (qPolyMakeMonic a) = a' := by
    rw [hmk, hlaEq]
    exact qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm hnorm fun z => by
      rw [qPoly_eval_mul, qPoly_eval_scale]
      have hlc : CComplex.ofRat (qPolyLead a') * CComplex.ofRat (1 / qPolyLead a') = 1 := by
        rw [← CComplex.ofRat_mul_grind, Rat.mul_comm, Rat.div_mul_cancel hla]; rfl
      change (CComplex.ofRat (qPolyLead a') + z * 0) * _ = _
      have : (CComplex.ofRat (qPolyLead a') + z * 0) *
          (CComplex.ofRat (1 / qPolyLead a') * evalQPolyComplex a' z) =
          (CComplex.ofRat (qPolyLead a') * CComplex.ofRat (1 / qPolyLead a')) *
            evalQPolyComplex a' z := by grind
      rw [this, hlc]; grind
  have hmul2 : qPolyMul [1 / qPolyLead a] a = qPolyMakeMonic a := by
    rw [hmk, hlaEq]
    exact qPoly_eq_of_normal_eval
      (qPolyNormalise_idemp_pub _).symm (qPolyNormalise_idemp_pub _).symm
      fun z => by
        rw [qPoly_eval_mul, qPoly_eval_scale, evalQPolyComplex_normalise]
        change (CComplex.ofRat (1 / qPolyLead a') + z * 0) * _ = _; grind
  have hmk_norm : qPolyIsNormal (qPolyMakeMonic a) := by
    rw [hmk]; exact (qPolyNormalise_idemp_pub _).symm
  have hmk_ne : qPolyMakeMonic a ≠ [] := fun h0 => by
    rw [h0] at hmul1
    have h0' : qPolyMul [qPolyLead a] [] = [] :=
      qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm rfl fun z => by
        rw [qPoly_eval_mul]; change _ * 0 = 0; grind
    rw [h0'] at hmul1; exact ha hmul1.symm
  have hget : ∀ i, (qPolyMakeMonic a).getD i 0 = (1 / qPolyLead a') * a'.getD i 0 := fun i => by
    rw [hmk]; exact qPolyScale_getD _ _ i
  have hlen : (qPolyMakeMonic a).length = a'.length := by
    have hge : a'.length ≤ (qPolyMakeMonic a).length := Classical.byContradiction fun hlt => by
      have h0 : (qPolyMakeMonic a).getD (a'.length - 1) 0 = 0 := list_getD_eq_zero_of_le (by omega)
      rw [hget] at h0
      have hlast : a'.getD (a'.length - 1) 0 = qPolyLead a' := by
        unfold qPolyLead; rw [← hnorm, polyLastD_eq_getD a' 0 ha]
      rw [hlast, Rat.div_mul_cancel hla] at h0
      exact absurd h0 (by decide)
    have hle : (qPolyMakeMonic a).length ≤ a'.length := Classical.byContradiction fun hgt => by
      have hl := qPolyIsNormal_last_ne_zero hmk_norm hmk_ne
      rw [hget, list_getD_eq_zero_of_le (by omega), Rat.mul_zero] at hl
      exact hl rfl
    omega
  have hlead : qPolyLead (qPolyMakeMonic a) = 1 := by
    unfold qPolyLead; rw [← hmk_norm, polyLastD_eq_getD _ 0 hmk_ne, hlen, hget]
    have hlast : a'.getD (a'.length - 1) 0 = qPolyLead a' := by
      unfold qPolyLead; rw [← hnorm, polyLastD_eq_getD a' 0 ha]
    rw [hlast, Rat.div_mul_cancel hla]
  exact ⟨⟨hmk_norm, hmk_ne, hlead⟩, hmul1, hmul2⟩

public theorem qPolyXgcdRef_spec (a b : FmpqPoly) :
    let res := qPolyXgcdRef a b
    qPolyXgcdSpec res.1 res.2.1 res.2.2 a b := by
  have hloop : ∀ (fuel : Nat) (a b : FmpqPoly),
      (qPolyNormalise b).length ≤ fuel →
      let res := qPolyXgcdAux fuel a b
      qPolyXgcdSpec res.1 res.2.1 res.2.2 a b := by
    intro fuel
    induction fuel with
    | zero =>
      intro a b hlen
      have hb0 : qPolyNormalise b = [] := by
        cases h : qPolyNormalise b with | nil => rfl | cons _ _ => rw [h] at hlen; simp at hlen
      simp only [qPolyXgcdAux]
      by_cases ha0 : qPolyNormalise a = []
      · simp only [ha0, ↓reduceIte]
        refine ⟨⟨rfl, Or.inl ⟨ha0, hb0, rfl⟩, ⟨[], by rw [ha0]; rfl⟩, ⟨[], by rw [hb0]; rfl⟩,
          fun d _ _ => ⟨[], rfl⟩⟩, rfl, rfl, rfl⟩
      · simp only [ha0, ↓reduceIte]
        obtain ⟨hmon, hmul1, hmul2⟩ := qPolyMakeMonic_isMonic ha0
        have hla : qPolyLead (qPolyNormalise a) ≠ 0 := by
          unfold qPolyLead; rw [qPolyNormalise_idemp_pub, polyLastD_eq_getD _ 0 ha0]
          exact qPolyIsNormal_last_ne_zero (qPolyNormalise_idemp_pub a).symm ha0
        have hsnorm : qPolyIsNormal [1 / qPolyLead (qPolyNormalise a)] := by
          have hnz : (1 : Rat) / qPolyLead (qPolyNormalise a) ≠ 0 := by
            intro h; have := congrArg (· * qPolyLead (qPolyNormalise a)) h
            rw [Rat.div_mul_cancel hla, Rat.zero_mul] at this; exact absurd this (by decide)
          simp [qPolyIsNormal, qPolyNormalise, hnz]
        have hmkEq : qPolyMakeMonic (qPolyNormalise a) = qPolyMakeMonic a := by
          unfold qPolyMakeMonic; rw [qPolyNormalise_idemp_pub]
        have hbez : qPolyAdd (qPolyMul [1 / qPolyLead (qPolyNormalise a)] a) (qPolyMul [] b) =
            qPolyMakeMonic (qPolyNormalise a) := by
          have h2 : qPolyLead (qPolyNormalise a) = qPolyLead a := by
            unfold qPolyLead; rw [qPolyNormalise_idemp_pub]
          rw [hmkEq, h2]
          exact qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm hmon.1 fun z => by
            rw [qPoly_eval_add, hmul2, qPoly_eval_mul]
            change _ + 0 * _ = _; grind
        refine ⟨⟨hmkEq ▸ hmon.1, Or.inr (hmkEq ▸ hmon), ⟨[qPolyLead a], by rw [hmkEq, ← hmul1]⟩,
          ⟨[], by rw [hb0]; rfl⟩, fun d hda _ => ?_⟩, hsnorm, rfl, hbez⟩
        rw [hmkEq, ← hmul2]; exact qPolyDivides_mul_left _ hda
    | succ f ih =>
      intro a b hlen
      simp only [qPolyXgcdAux]
      let b' := qPolyNormalise b
      by_cases hb0 : b' = []
      · have hb0' : qPolyNormalise b = [] := hb0
        simp only [hb0', ↓reduceIte]
        by_cases ha0 : qPolyNormalise a = []
        · simp only [ha0, ↓reduceIte]
          refine ⟨⟨rfl, Or.inl ⟨ha0, hb0', rfl⟩, ⟨[], by rw [ha0]; rfl⟩, ⟨[], by rw [hb0']; rfl⟩,
            fun d _ _ => ⟨[], rfl⟩⟩, rfl, rfl, rfl⟩
        · simp only [ha0, ↓reduceIte]
          obtain ⟨hmon, hmul1, hmul2⟩ := qPolyMakeMonic_isMonic ha0
          have hla : qPolyLead (qPolyNormalise a) ≠ 0 := by
            unfold qPolyLead; rw [qPolyNormalise_idemp_pub, polyLastD_eq_getD _ 0 ha0]
            exact qPolyIsNormal_last_ne_zero (qPolyNormalise_idemp_pub a).symm ha0
          have hsnorm : qPolyIsNormal [1 / qPolyLead (qPolyNormalise a)] := by
            have hnz : (1 : Rat) / qPolyLead (qPolyNormalise a) ≠ 0 := by
              intro h; have := congrArg (· * qPolyLead (qPolyNormalise a)) h
              rw [Rat.div_mul_cancel hla, Rat.zero_mul] at this; exact absurd this (by decide)
            simp [qPolyIsNormal, qPolyNormalise, hnz]
          have hmkEq : qPolyMakeMonic (qPolyNormalise a) = qPolyMakeMonic a := by
            unfold qPolyMakeMonic; rw [qPolyNormalise_idemp_pub]
          have hbez : qPolyAdd (qPolyMul [1 / qPolyLead (qPolyNormalise a)] a) (qPolyMul [] b) =
              qPolyMakeMonic (qPolyNormalise a) := by
            have h2 : qPolyLead (qPolyNormalise a) = qPolyLead a := by
              unfold qPolyLead; rw [qPolyNormalise_idemp_pub]
            rw [hmkEq, h2]
            exact qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm hmon.1 fun z => by
              rw [qPoly_eval_add, hmul2, qPoly_eval_mul]
              change _ + 0 * _ = _; grind
          refine ⟨⟨hmkEq ▸ hmon.1, Or.inr (hmkEq ▸ hmon), ⟨[qPolyLead a], by rw [hmkEq, ← hmul1]⟩,
            ⟨[], by rw [hb0']; rfl⟩, fun d hda _ => ?_⟩, hsnorm, rfl, hbez⟩
          rw [hmkEq, ← hmul2]; exact qPolyDivides_mul_left _ hda
      · have hb0' : qPolyNormalise b ≠ [] := hb0
        simp only [hb0', ↓reduceIte]
        have hdm := qPolyDivMod_spec (a := a) (b := b') (by rwa [qPolyNormalise_idemp_pub])
        dsimp only at hdm
        obtain ⟨_, _, hrnorm, hrlt, haeq⟩ := hdm
        rw [qPolyNormalise_idemp_pub] at hrlt haeq
        let qr := qPolyDivMod a b'
        have hrlen : (qPolyNormalise qr.2).length ≤ f := by
          rw [← hrnorm]
          rcases hrlt with h0 | hlt
          · rw [h0]; simp
          · omega
        have hrec := ih b' qr.2 hrlen
        dsimp only at hrec
        let res := qPolyXgcdAux f b' qr.2
        obtain ⟨⟨hgnorm, hgmon, hgb', hgr, hgmax⟩, hs1norm, ht1norm, hbez1⟩ := hrec
        have hgb : qPolyDivides res.1 b := by
          obtain ⟨q', hq'⟩ := hgb'
          rw [qPolyNormalise_idemp_pub] at hq'
          exact ⟨q', hq'⟩
        have hga : qPolyDivides res.1 a := by
          have h1 := qPolyDivides_add (qPolyDivides_mul_left qr.1 hgb') hgr
          obtain ⟨q', hq'⟩ := h1
          rw [← haeq, qPolyNormalise_idemp_pub] at hq'
          exact ⟨q', hq'⟩
        have hbez : qPolyAdd (qPolyMul res.2.2 a)
            (qPolyMul (qPolySub res.2.1 (qPolyMul res.2.2 qr.1)) b) = res.1 :=
          qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm hgnorm fun z => by
            have e1 := congrArg (fun p => evalQPolyComplex p z) haeq
            have e2 := congrArg (fun p => evalQPolyComplex p z) hbez1
            dsimp only [b', qr, res] at e1 e2 ⊢
            simp only [evalQPolyComplex_normalise, qPoly_eval_add, qPoly_eval_mul,
              qPoly_eval_sub] at e1 e2 ⊢
            grind
        refine ⟨⟨hgnorm, ?_, hga, hgb, fun d hda hdb => ?_⟩, ht1norm,
          (qPolyNormalise_idemp_pub _).symm, hbez⟩
        · rcases hgmon with ⟨hb'0, _, _⟩ | hmon
          · rw [qPolyNormalise_idemp_pub] at hb'0; exact absurd hb'0 hb0
          · exact Or.inr hmon
        · rw [← hbez]
          exact qPolyDivides_add (qPolyDivides_mul_left _ hda) (qPolyDivides_mul_left _ hdb)
  exact hloop ((qPolyNormalise b).length + 1) a b (by omega)

/-- Clear denominators of a rational polynomial `q : FmpqPoly` to an integer polynomial. -/
private def qPolyClearDen (q : FmpqPoly) : FmpzPoly :=
  let den := q.foldl (fun acc r => acc * r.den) 1
  q.map fun r => r.num * ((den / r.den : Nat) : Int)

private theorem qPolyClearDen_eq (q : FmpqPoly) :
    ∃ D : Nat, 0 < D ∧ zPolyToQ (qPolyClearDen q) = q.map fun r => (D : Rat) * r := by
  let D := q.foldl (fun acc r => acc * r.den) 1
  have hD : ∀ (l : FmpqPoly) (init : Nat), 0 < init →
      0 < l.foldl (fun acc r => acc * r.den) init ∧
      ∀ r ∈ l, r.den ∣ l.foldl (fun acc r => acc * r.den) init := by
    intro l
    induction l with
    | nil => intro init hi; exact ⟨hi, fun _ h => nomatch h⟩
    | cons x xs ih =>
      intro init hi
      have hxpos : 0 < x.den := Nat.pos_of_ne_zero x.den_nz
      have hmul : 0 < init * x.den := Nat.mul_pos hi hxpos
      obtain ⟨hpos, hdvd⟩ := ih (init * x.den) hmul
      have hfold_mul : ∀ (ys : FmpqPoly) (a : Nat),
          a ∣ ys.foldl (fun acc r => acc * r.den) a := by
        intro ys; induction ys with
        | nil => intro a; exact Nat.dvd_refl a
        | cons y ys' ihy =>
          intro a; exact Nat.dvd_trans (Nat.dvd_mul_right a y.den) (ihy (a * y.den))
      refine ⟨hpos, fun r hr => ?_⟩
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hxs
      · exact Nat.dvd_trans (Nat.dvd_mul_left r.den init) (hfold_mul xs (init * r.den))
      · exact hdvd r hxs
  obtain ⟨hDpos, hDdvd⟩ := hD q 1 (by omega)
  refine ⟨D, hDpos, ?_⟩
  unfold zPolyToQ qPolyClearDen; rw [List.map_map]
  apply List.map_congr_left; intro r hr
  dsimp only [Function.comp_def]
  have hd_pos : 0 < r.den := Nat.pos_of_ne_zero r.den_nz
  have hd_ne : (r.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hd_pos)
  have hmul_div : (D / r.den) * r.den = D := Nat.div_mul_cancel (hDdvd r hr)
  have hr_eq : r * (r.den : Rat) = (r.num : Rat) := by
    conv => lhs; arg 1; rw [← Rat.mkRat_self r, Rat.mkRat_eq_div]
    exact Rat.div_mul_cancel hd_ne
  rw [Rat.intCast_mul, Rat.intCast_natCast]
  have h1 : ((r.num : Rat) * ((D / r.den : Nat) : Rat)) * (r.den : Rat) =
      ((D : Rat) * r) * (r.den : Rat) := by
    calc ((r.num : Rat) * ((D / r.den : Nat) : Rat)) * (r.den : Rat)
        = (r.num : Rat) * (((D / r.den) * r.den : Nat) : Rat) := by
            rw [Rat.natCast_mul]; grind
      _ = (r.num : Rat) * (D : Rat) := by rw [hmul_div]
      _ = (D : Rat) * (r * (r.den : Rat)) := by rw [hr_eq]; grind
      _ = ((D : Rat) * r) * (r.den : Rat) := by grind
  have h0 : ((r.num : Rat) * ((D / r.den : Nat) : Rat) - (D : Rat) * r) * (r.den : Rat) = 0 := by
    grind
  rcases Rat.mul_eq_zero.mp h0 with h | h
  · grind
  · exact absurd h hd_ne

theorem zPolyDivides_of_qPolyDivides {d a : FmpzPoly} (hd : zPolyIsPrimitive d)
    (hdiv : qPolyDivides (zPolyToQ d) (zPolyToQ a)) : zPolyDivides d a := by
  obtain ⟨q, hq⟩ := hdiv
  obtain ⟨D, hDpos, hDq⟩ := qPolyClearDen_eq q
  have hDne : (D : Int) ≠ 0 := by omega
  have hmul : zPolyScale (D : Int) a = zPolyMul (qPolyClearDen q) d := by
    have h1 := qPoly_normalise_eq_of_eval_complex
      (p := zPolyToQ (zPolyScale (D : Int) a))
      (q := zPolyToQ (zPolyMul (qPolyClearDen q) d)) fun z => by
        rw [← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyComplex_eq_evalQPolyComplex,
          evalZPolyComplex_scale, evalZPolyComplex_mul, evalZPolyComplex_eq_evalQPolyComplex,
          evalZPolyComplex_eq_evalQPolyComplex, evalZPolyComplex_eq_evalQPolyComplex]
        have hqC := congrArg (fun p => evalQPolyComplex p z) hq
        rw [evalQPolyComplex_normalise, qPoly_eval_mul] at hqC
        have hDqC : evalQPolyComplex (zPolyToQ (qPolyClearDen q)) z =
            CComplex.ofRat (D : Rat) * evalQPolyComplex q z := by
          rw [hDq, ← evalQPolyComplex_normalise]
          exact qPoly_eval_scale (D : Rat) q z
        rw [hqC, hDqC, Rat.intCast_natCast]; grind
    rw [zPolyToQ_normalise, zPolyToQ_normalise] at h1
    have h2 := zPolyToQ_inj h1
    simpa [zPolyScale, zPolyMul, zPolyNormalise_idemp] using h2
  exact zPolyDivides_of_scale_divides hDne hd ⟨qPolyClearDen q, by
    unfold zPolyScale; rw [zPolyNormalise_idemp]; exact hmul⟩

theorem qPolyDivides_of_zPolyDivides {d a : FmpzPoly} (h : zPolyDivides d a) :
    qPolyDivides (zPolyToQ d) (zPolyToQ a) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨zPolyToQ q, ?_⟩
  rw [zPolyToQ_normalise, hq]
  have hnormZ : qPolyIsNormal (zPolyToQ (zPolyMul q d)) := by
    unfold qPolyIsNormal; rw [zPolyToQ_normalise]
    unfold zPolyMul; rw [zPolyNormalise_idemp]
  exact qPoly_eq_of_normal_eval hnormZ (qPolyNormalise_idemp_pub _).symm fun z => by
    rw [← evalZPolyComplex_eq_evalQPolyComplex, evalZPolyComplex_mul,
      qPoly_eval_mul, evalZPolyComplex_eq_evalQPolyComplex,
      evalZPolyComplex_eq_evalQPolyComplex]

/-- **Check-the-Witness Modular GCD Soundness (`zPolyIsGcd_of_modular_witness`):**
For primitive `u, v`, any primitive positive-lc common divisor `H` whose length attains the
modular upper bound `glen` IS the exact GCD over `Z[x]` (and if `glen = 1`, `[1]` is the GCD)! -/
public theorem zPolyIsGcd_of_modular_witness {u v : FmpzPoly} {glen : Nat}
    (hu : zPolyIsPrimitive u) (_hv : zPolyIsPrimitive v)
    (hbound : ∀ D : FmpzPoly, zPolyIsNormal D → zPolyDivides D u → zPolyDivides D v →
      D.length ≤ glen) :
    (glen = 1 → zPolyIsGcd [1] u v) ∧
    (∀ H : FmpzPoly, zPolyIsPrimitive H → H.length = glen →
      zPolyDivides H u → zPolyDivides H v → zPolyIsGcd H u v) := by
  have hzGcd_exists : ∃ G : FmpzPoly, zPolyIsGcd G u v ∧ zPolyIsPrimitive G := by
    let res := qPolyXgcdRef (zPolyToQ u) (zPolyToQ v)
    have hspec := qPolyXgcdRef_spec (zPolyToQ u) (zPolyToQ v)
    dsimp only at hspec
    obtain ⟨⟨hgnorm, hgmon, hgu, hgv, hgmax⟩, _, _, _⟩ := hspec
    have hgne : res.1 ≠ [] := by
      rcases hgmon with ⟨hu0, _, _⟩ | hm
      · rw [zPolyToQ_normalise, ← hu.1] at hu0
        cases h' : u with
        | nil => exact absurd h' hu.2.1
        | cons _ _ => simp [zPolyToQ, h'] at hu0
      · exact hm.2.1
    obtain ⟨D, hDpos, hDg⟩ := qPolyClearDen_eq res.1
    have hDne : (D : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hDpos)
    have hcd_ne : zPolyNormalise (qPolyClearDen res.1) ≠ [] := by
      intro h0
      have h1 := zPolyToQ_normalise (qPolyClearDen res.1)
      rw [h0] at h1; simp only [zPolyToQ, List.map_nil] at h1
      have h2 : qPolyScale (D : Rat) res.1 = [] := by
        unfold qPolyScale; rw [← hDg]; exact h1
      have h3 := congrArg (fun p => p.getD (res.1.length - 1) 0) h2
      rw [qPolyScale_getD, List.getD_nil] at h3
      have hl := qPolyIsNormal_last_ne_zero hgnorm hgne
      rcases Rat.mul_eq_zero.mp h3 with h3a | h3b
      · exact hDne h3a
      · exact hl h3b
    let G := zPolyPrimitivePart (qPolyClearDen res.1)
    have hGp := (zPolyPrimitivePart_props hcd_ne).1
    have hG_qequiv : qPolyDivides (zPolyToQ G) res.1 ∧ qPolyDivides res.1 (zPolyToQ G) := by
      have hsc := zPolyScale_content_primitivePart (qPolyClearDen res.1)
      dsimp only at hsc
      let c : Int := if zPolyLead (qPolyClearDen res.1) < 0 then
        -(zPolyContent (qPolyClearDen res.1) : Int) else (zPolyContent (qPolyClearDen res.1) : Int)
      change zPolyScale c G = zPolyNormalise (qPolyClearDen res.1) at hsc
      have hcpos : 0 < zPolyContent (qPolyClearDen res.1) := zPolyContent_pos hcd_ne
      have hcne : (c : Rat) ≠ 0 := by
        have : c ≠ 0 := by dsimp only [c]; split <;> omega
        intro h; exact this (Rat.intCast_inj.mp h)
      have hrel : ∀ z : CComplex,
          CComplex.ofRat (c : Rat) * evalQPolyComplex (zPolyToQ G) z =
          CComplex.ofRat (D : Rat) * evalQPolyComplex res.1 z := fun z => by
        have h1 := congrArg (fun p => evalZPolyComplex p z) hsc
        rw [evalZPolyComplex_scale, evalZPolyComplex_normalise,
          evalZPolyComplex_eq_evalQPolyComplex, evalZPolyComplex_eq_evalQPolyComplex, hDg] at h1
        have h2 : evalQPolyComplex (res.1.map fun r => (D : Rat) * r) z =
            CComplex.ofRat (D : Rat) * evalQPolyComplex res.1 z := by
          rw [← evalQPolyComplex_normalise]; exact qPoly_eval_scale (D : Rat) res.1 z
        rw [← h2]; exact h1
      constructor
      · refine ⟨[(c : Rat) / (D : Rat)], ?_⟩
        rw [← hgnorm]
        exact qPoly_eq_of_normal_eval hgnorm (qPolyNormalise_idemp_pub _).symm fun z => by
          rw [qPoly_eval_mul]
          change _ = (CComplex.ofRat ((c : Rat) / (D : Rat)) + z * 0) * _
          have hDnz : CComplex.ofRat (D : Rat) ≠ 0 := fun h =>
            hDne (CReal.ofRat_inj.mp (congrArg Prod.fst h))
          have hdiv : CComplex.ofRat ((c : Rat) / (D : Rat)) * CComplex.ofRat (D : Rat) =
              CComplex.ofRat (c : Rat) := by
            rw [← CComplex.ofRat_mul_grind, Rat.div_mul_cancel hDne]
          have hstep := hrel z
          have hm : CComplex.ofRat (D : Rat) * evalQPolyComplex res.1 z =
              CComplex.ofRat (D : Rat) *
                ((CComplex.ofRat ((c : Rat) / (D : Rat)) + z * 0) *
                  evalQPolyComplex (zPolyToQ G) z) := by
            rw [← hstep]
            have : CComplex.ofRat (D : Rat) * ((CComplex.ofRat ((c : Rat) / (D : Rat)) + z * 0) *
                evalQPolyComplex (zPolyToQ G) z) =
                (CComplex.ofRat ((c : Rat) / (D : Rat)) * CComplex.ofRat (D : Rat)) *
                  evalQPolyComplex (zPolyToQ G) z := by grind
            rw [this, hdiv]
          have h0 : CComplex.ofRat (D : Rat) * (evalQPolyComplex res.1 z -
              (CComplex.ofRat ((c : Rat) / (D : Rat)) + z * 0) *
                evalQPolyComplex (zPolyToQ G) z) = 0 := by grind
          rcases CComplex.cMul_eq_zero_iff.mp h0 with h | h
          · exact absurd h hDnz
          · grind
      · refine ⟨[(D : Rat) / (c : Rat)], ?_⟩
        have hGnormQ : qPolyIsNormal (zPolyToQ G) := by
          unfold qPolyIsNormal; rw [zPolyToQ_normalise, ← hGp.1]
        rw [← hGnormQ]
        exact qPoly_eq_of_normal_eval hGnormQ (qPolyNormalise_idemp_pub _).symm fun z => by
          rw [qPoly_eval_mul]
          change _ = (CComplex.ofRat ((D : Rat) / (c : Rat)) + z * 0) * _
          have hcnz : CComplex.ofRat (c : Rat) ≠ 0 := fun h =>
            hcne (CReal.ofRat_inj.mp (congrArg Prod.fst h))
          have hdiv : CComplex.ofRat ((D : Rat) / (c : Rat)) * CComplex.ofRat (c : Rat) =
              CComplex.ofRat (D : Rat) := by
            rw [← CComplex.ofRat_mul_grind, Rat.div_mul_cancel hcne]
          have hstep := hrel z
          have h0 : CComplex.ofRat (c : Rat) * (evalQPolyComplex (zPolyToQ G) z -
              (CComplex.ofRat ((D : Rat) / (c : Rat)) + z * 0) *
                evalQPolyComplex res.1 z) = 0 := by
            have hprod : CComplex.ofRat (c : Rat) *
                ((CComplex.ofRat ((D : Rat) / (c : Rat)) + z * 0) *
                evalQPolyComplex res.1 z) =
                (CComplex.ofRat ((D : Rat) / (c : Rat)) * CComplex.ofRat (c : Rat)) *
                  evalQPolyComplex res.1 z := by grind
            rw [show CComplex.ofRat (c : Rat) * (evalQPolyComplex (zPolyToQ G) z -
                (CComplex.ofRat ((D : Rat) / (c : Rat)) + z * 0) * evalQPolyComplex res.1 z) =
                CComplex.ofRat (c : Rat) * evalQPolyComplex (zPolyToQ G) z -
                CComplex.ofRat (c : Rat) * ((CComplex.ofRat ((D : Rat) / (c : Rat)) + z * 0) *
                  evalQPolyComplex res.1 z) by grind, hprod, hdiv, hstep]; grind
          rcases CComplex.cMul_eq_zero_iff.mp h0 with h | h
          · exact absurd h hcnz
          · grind
    have hGu : zPolyDivides G u :=
      zPolyDivides_of_qPolyDivides hGp (qPolyDivides_trans hG_qequiv.1 hgu)
    have hGv : zPolyDivides G v :=
      zPolyDivides_of_qPolyDivides hGp (qPolyDivides_trans hG_qequiv.1 hgv)
    refine ⟨G, ⟨hGp.1, Or.inr hGp.2.2.2, hGu, hGv, fun d hdu hdv => ?_⟩, hGp⟩
    by_cases hd0 : zPolyNormalise d = []
    · exfalso; obtain ⟨q', hq'⟩ := hdu
      rw [← zPolyMul_normalise_right, hd0, zPolyMul_zero, ← hu.1] at hq'; exact hu.2.1 hq'
    · have hdc : zPolyContent d = 1 := by
        obtain ⟨q', hq'⟩ := hdu; rw [← hu.1] at hq'
        have h1 := congrArg zPolyContent hq'; rw [hu.2.2.1, zPolyContent_mul] at h1
        exact Nat.eq_one_of_mul_eq_one_left h1.symm
      have hpd := (zPolyPrimitivePart_props hd0).1
      have hqd : qPolyDivides (zPolyToQ d) (zPolyToQ G) :=
        qPolyDivides_trans (hgmax (zPolyToQ d) (qPolyDivides_of_zPolyDivides hdu)
          (qPolyDivides_of_zPolyDivides hdv)) hG_qequiv.2
      have hsd := zPolyScale_content_primitivePart d; dsimp only at hsd
      rw [hdc] at hsd
      by_cases hl : zPolyLead d < 0
      · simp only [hl, ↓reduceIte] at hsd
        have hpd_G : zPolyDivides (zPolyPrimitivePart d) G :=
          zPolyDivides_of_qPolyDivides hpd (qPolyDivides_trans
            (qPolyDivides_of_zPolyDivides ⟨[-1], by rw [← zPolyScale_eq_mul_const]; exact hsd.symm⟩)
            hqd)
        exact zPolyDivides_trans ⟨[-1], by
          rw [← zPolyPrimitivePart_normal d, ← zPolyMul_normalise_right [-1] d, ← hsd,
            ← zPolyScale_eq_mul_const, zPolyScale_scale,
            show (-1 : Int) * -(1 : Nat) = 1 by decide, zPolyScale_one,
            ← zPolyPrimitivePart_normal d]⟩ hpd_G
      · simp only [hl, ↓reduceIte] at hsd
        change zPolyScale 1 (zPolyPrimitivePart d) = zPolyNormalise d at hsd
        rw [zPolyScale_one, ← zPolyPrimitivePart_normal d] at hsd
        have hpd_G : zPolyDivides (zPolyPrimitivePart d) G := by
          apply zPolyDivides_of_qPolyDivides hpd
          obtain ⟨q', hq'⟩ := hqd
          refine ⟨q', ?_⟩
          rw [hq']
          have hdn : zPolyNormalise d = zPolyPrimitivePart d := hsd.symm
          exact qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm
            (qPolyNormalise_idemp_pub _).symm fun z => by
              rw [qPoly_eval_mul, qPoly_eval_mul,
                ← evalZPolyComplex_eq_evalQPolyComplex,
                ← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyComplex_normalise d, hdn]
        obtain ⟨q', hq'⟩ := hpd_G
        exact ⟨q', by rwa [← zPolyMul_normalise_right q' d, ← hsd]⟩
  obtain ⟨G, hGgcd, hGp⟩ := hzGcd_exists
  have hGle : G.length ≤ glen := hbound G hGp.1 hGgcd.2.2.1 hGgcd.2.2.2.1
  constructor
  · intro hglen1
    have hG1 : G = [1] := by
      cases hG : G with
      | nil => exact absurd hG hGp.2.1
      | cons c cs =>
        cases cs with
        | cons _ _ => rw [hG] at hGle; simp at hGle; omega
        | nil =>
          have hc1 : c.natAbs = 1 := by
            have := hGp.2.2.1; rw [hG] at this; simpa [zPolyContent] using this
          have hcp : 0 < c := by
            have := hGp.2.2.2; rw [hG] at this
            unfold zPolyLead at this; rw [← hG, ← hGp.1, hG] at this; simpa [polyLastD] using this
          have : c = 1 := by omega
          rw [this]
    rwa [← hG1]
  · intro H hHp hHlen hHu hHv
    obtain ⟨q, hq⟩ := hGgcd.2.2.2.2 H hHu hHv
    rw [← hGp.1] at hq
    have hqne : zPolyNormalise q ≠ [] := fun h0 => by
      rw [← zPolyMul_normalise_left, h0, zPolyZero_mul] at hq; exact hGp.2.1 hq
    rw [← zPolyMul_normalise_left] at hq
    have hml := zPolyMul_lead_length (zPolyIsNormal_normalise q) hHp.1 hqne hHp.2.1
    rw [← hq] at hml
    have hqlen : (zPolyNormalise q).length = 1 := by
      have h1 : 1 ≤ (zPolyNormalise q).length := by
        cases h' : zPolyNormalise q with | nil => exact absurd h' hqne | cons _ _ => simp
      omega
    cases hnq : zPolyNormalise q with
    | nil => exact absurd hnq hqne
    | cons c cs =>
      cases cs with
      | cons _ _ => rw [hnq] at hqlen; simp at hqlen
      | nil =>
        have hcnt := congrArg zPolyContent hq
        rw [hnq, zPolyContent_mul, hGp.2.2.1, hHp.2.2.1, Nat.mul_one] at hcnt
        have hca : c.natAbs = 1 := by simpa [zPolyContent] using hcnt.symm
        have hlq : zPolyLead [c] = c := by
          rw [zPolyLead_eq_getD (hnq ▸ zPolyIsNormal_normalise q) (by simp)]; rfl
        have hcp : 0 < c := Classical.byContradiction fun hle => by
          have hm := hml.2; rw [hnq, hlq] at hm
          have h1 := hGp.2.2.2; have h2 := hHp.2.2.2
          have : c * zPolyLead H ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
        have hc1 : c = 1 := by omega
        have hGH : G = H := by
          rw [hq, hnq, hc1, show [1] = zPolyOne from rfl, zPolyOne_mul, ← hHp.1]
        rwa [← hGH]

/-! ## 4. Monic Division & Cyclotomic Polynomial Family Existence (`cyclotomicPhi`) -/

/-- Exact division `(q, r)` by a **monic** integer polynomial `b` in `Z[x]`. -/
private def zPolyMonicDivAux (b : FmpzPoly) : Nat → FmpzPoly → FmpzPoly → FmpzPoly × FmpzPoly
  | 0, q, r => (zPolyNormalise q, zPolyNormalise r)
  | fuel + 1, q, r =>
    let r' := zPolyNormalise r
    if r'.length < b.length then (zPolyNormalise q, r')
    else
      let shift := r'.length - b.length
      let c := zPolyLead r'
      let term : FmpzPoly := zPolyShift shift [c]
      zPolyMonicDivAux b fuel (zPolyAdd q term) (zPolySub r' (zPolyMul term b))

def zPolyMonicDiv (a b : FmpzPoly) : FmpzPoly × FmpzPoly :=
  let a' := zPolyNormalise a
  zPolyMonicDivAux (zPolyNormalise b) (a'.length + 1) [] a'

theorem zPolyMonicDiv_spec {a b : FmpzPoly} (hb : zPolyIsMonic b) :
    let qr := zPolyMonicDiv a b
    zPolyIsNormal qr.1 ∧ zPolyIsNormal qr.2 ∧
    (qr.2 = [] ∨ qr.2.length < b.length) ∧
    zPolyNormalise a = zPolyAdd (zPolyMul qr.1 b) qr.2 := by
  have hloop : ∀ (fuel : Nat) (q r : FmpzPoly),
      (zPolyNormalise r).length ≤ fuel →
      zPolyNormalise a = zPolyAdd (zPolyMul q b) r →
      let qr := zPolyMonicDivAux b fuel q r
      zPolyIsNormal qr.1 ∧ zPolyIsNormal qr.2 ∧
      (qr.2 = [] ∨ qr.2.length < b.length) ∧
      zPolyNormalise a = zPolyAdd (zPolyMul qr.1 b) qr.2 := by
    intro fuel
    induction fuel with
    | zero =>
      intro q r hlen heq
      have hr0 : zPolyNormalise r = [] := by
        cases h : zPolyNormalise r with | nil => rfl | cons _ _ => rw [h] at hlen; simp at hlen
      simp only [zPolyMonicDivAux]
      refine ⟨zPolyIsNormal_normalise _, zPolyIsNormal_normalise _, Or.inl hr0, ?_⟩
      rw [heq]; unfold zPolyAdd; exact zPolyNormalise_eq_of_eval_complex fun z => by
        simp only [evalZPolyComplex_addRaw, evalZPolyComplex_mul, evalZPolyComplex_normalise]
    | succ f ih =>
      intro q r hlen heq
      simp only [zPolyMonicDivAux]
      split
      · rename_i hlt
        refine ⟨zPolyIsNormal_normalise _, zPolyIsNormal_normalise _, Or.inr hlt, ?_⟩
        rw [heq]; unfold zPolyAdd; exact zPolyNormalise_eq_of_eval_complex fun z => by
          simp only [evalZPolyComplex_addRaw, evalZPolyComplex_mul, evalZPolyComplex_normalise]
      · rename_i hlt
        have hbpos : 1 ≤ b.length := by
          cases h' : b with | nil => exact absurd h' hb.2.1 | cons _ _ => simp
        have hr'ne : zPolyNormalise r ≠ [] := fun h0 => by
          have h0l : (zPolyNormalise r).length = 0 := by rw [h0]; rfl
          omega
        let shift := (zPolyNormalise r).length - b.length
        let c := zPolyLead (zPolyNormalise r)
        let term : FmpzPoly := zPolyShift shift [c]
        let r'' := zPolySub (zPolyNormalise r) (zPolyMul term b)
        have htop_zero : ∀ k, (zPolyNormalise r).length - 1 ≤ k → r''.getD k 0 = 0 := by
          intro k hk
          dsimp only [r'']; rw [zPolySub_getD, zPolyMul_getD]
          have hterm_get : ∀ i, term.getD i 0 = if i = shift then c else 0 := fun i => by
            dsimp only [term]; rw [zPolyShift_getD]
            by_cases hi : i < shift
            · simp [hi, show i ≠ shift by omega]
            · by_cases he : i = shift
              · subst he; simp
              · simp only [hi, he, ↓reduceIte]
                exact list_getD_eq_zero_of_le (l := [c]) (by simp; omega)
          have hs_le : shift ≤ k := by omega
          have hmul_k : intSum (fun i => term.getD i 0 * b.getD (k - i) 0) (k + 1) =
              c * b.getD (k - shift) 0 := by
            rw [intSum_single (fun i => term.getD i 0 * b.getD (k - i) 0) (idx := shift) (by omega)
              (fun i _ hne => by rw [hterm_get i]; simp [hne])]
            rw [hterm_get shift]; simp
          rw [hmul_k]
          by_cases hkeq : k = (zPolyNormalise r).length - 1
          · subst hkeq
            rw [show (zPolyNormalise r).length - 1 - shift = b.length - 1 by omega,
              ← zPolyLead_eq_getD hb.1 hb.2.1, hb.2.2, Int.mul_one,
              ← zPolyLead_eq_getD (zPolyIsNormal_normalise r) hr'ne]; omega
          · rw [list_getD_eq_zero_of_le (by omega), list_getD_eq_zero_of_le (by omega),
              Int.mul_zero]; omega
        have hr''len : (zPolyNormalise r'').length ≤ f := by
          have hr'pos : 1 ≤ (zPolyNormalise r).length := by
            cases h' : zPolyNormalise r with | nil => exact absurd h' hr'ne | cons _ _ => simp
          by_cases hr''0 : zPolyNormalise r'' = []
          · rw [hr''0]; simp
          · have hlt' : (zPolyNormalise r'').length ≤ (zPolyNormalise r).length - 1 :=
              Classical.byContradiction fun hgt => by
                have hl := zPolyIsNormal_last_ne_zero (zPolyIsNormal_normalise r'') hr''0
                rw [zPolyNormalise_getD] at hl
                exact hl (htop_zero _ (by omega))
            omega
        apply ih (zPolyAdd q term) r'' hr''len
        rw [heq]
        have := zPolyNormalise_eq_of_eval_complex
          (a := zPolyAdd (zPolyMul q b) r)
          (b := zPolyAdd (zPolyMul (zPolyAdd q term) b) r'') fun z => by
            dsimp only [r'']
            simp only [evalZPolyComplex_add, evalZPolyComplex_mul, evalZPolyComplex_sub,
              evalZPolyComplex_normalise]; grind
        simpa [zPolyAdd, zPolyNormalise_idemp] using this
  unfold zPolyMonicDiv; rw [← hb.1]
  exact hloop ((zPolyNormalise a).length + 1) [] (zPolyNormalise a) (by
    rw [zPolyNormalise_idemp]; omega) (by
      unfold zPolyAdd; exact zPolyNormalise_eq_of_eval_complex fun z => by
        simp only [evalZPolyComplex_addRaw, evalZPolyComplex_mul, evalZPolyComplex_normalise]
        change _ = 0 * _ + _; grind)

theorem zPolyDivides_of_monic_qPolyDivides {a b : FmpzPoly} (hb : zPolyIsMonic b)
    (hdiv : qPolyDivides (zPolyToQ b) (zPolyToQ a)) : zPolyDivides b a := by
  have hbprim : zPolyIsPrimitive b := by
    refine ⟨hb.1, hb.2.1, ?_, by rw [hb.2.2]; omega⟩
    have hd := zPolyContent_dvd_getD b (b.length - 1)
    rw [← zPolyLead_eq_getD hb.1 hb.2.1, hb.2.2] at hd
    have h1 := Int.ofNat_dvd_left.mp hd
    exact Nat.eq_one_of_dvd_one h1
  exact zPolyDivides_of_qPolyDivides hbprim hdiv

theorem zPolyIsMonic_mul {a b : FmpzPoly} (ha : zPolyIsMonic a) (hb : zPolyIsMonic b) :
    zPolyIsMonic (zPolyMul a b) := by
  have hml := zPolyMul_lead_length ha.1 hb.1 ha.2.1 hb.2.1
  have hne : zPolyMul a b ≠ [] := fun h0 => by
    rcases (zPolyMul_eq_zero_iff a b).mp h0 with h | h
    · rw [← ha.1] at h; exact ha.2.1 h
    · rw [← hb.1] at h; exact hb.2.1 h
  refine ⟨zPolyIsNormal_normalise _, hne, ?_⟩
  rw [hml.2, ha.2.2, hb.2.2]; decide

theorem zPolyIsMonic_xnMinusOne {n : Nat} (hn : 1 ≤ n) : zPolyIsMonic (zPolyXnMinusOne n) := by
  cases n with
  | zero => omega
  | succ k =>
    have hne : zPolyXnMinusOne (k + 1) ≠ [] := by simp [zPolyXnMinusOne]
    have hlast : (zPolyXnMinusOne (k + 1)).getD ((zPolyXnMinusOne (k + 1)).length - 1) 0 = 1 := by
      simp only [zPolyXnMinusOne, List.length_cons, List.length_append, List.length_replicate]
      rw [list_getD_lt (by simp)]
      simp [List.getElem_append_right]
    have hnorm : zPolyIsNormal (zPolyXnMinusOne (k + 1)) :=
      zPolyIsNormal_of_last_ne_zero (Or.inr (by rw [hlast]; decide))
    exact ⟨hnorm, hne, by rw [zPolyLead_eq_getD hnorm hne, hlast]⟩

/-- Geometric sum `1 + x^d + ... + x^{(k-1)*d}` in `Z[x]`. -/
private def zPolyGeomSum (d : Nat) : Nat → FmpzPoly
  | 0 => []
  | k + 1 => zPolyAdd (zPolyGeomSum d k) (zPolyShift (k * d) [1])

private theorem evalZPolyComplex_geomSum (d k : Nat) (z : CComplex) :
    evalZPolyComplex (zPolyGeomSum d k) z * (z ^ d - 1) = z ^ (k * d) - 1 := by
  induction k with
  | zero =>
    simp only [zPolyGeomSum, Nat.zero_mul]
    change (0 : CComplex) * (z ^ d - 1) = 1 - 1; grind
  | succ m ih =>
    simp only [zPolyGeomSum, evalZPolyComplex_add, evalZPolyComplex_shift]
    have hpow : z ^ ((m + 1) * d) = z ^ (m * d) * z ^ d := by
      have h1 : (m + 1) * d = d + m * d := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [h1]
      have hadd : ∀ a b : Nat, z ^ (a + b) = z ^ a * z ^ b := by
        intro a b; induction a with
        | zero => rw [Nat.zero_add]; change z ^ b = 1 * z ^ b; grind
        | succ t iht =>
          rw [Nat.succ_add]; change z * z ^ (t + b) = (z * z ^ t) * z ^ b; rw [iht]; grind
      rw [hadd]; grind
    have h1c : evalZPolyComplex [1] z = 1 := evalZPolyComplex_one z
    rw [hpow, h1c]
    have h2 : (evalZPolyComplex (zPolyGeomSum d m) z + z ^ (m * d) * 1) * (z ^ d - 1) =
        evalZPolyComplex (zPolyGeomSum d m) z * (z ^ d - 1) + z ^ (m * d) * (z ^ d - 1) := by grind
    rw [h2, ih]; grind

theorem zPolyDivides_xnMinusOne_of_dvd {d n : Nat} (hd : 1 ≤ d) (hdvd : d ∣ n) :
    zPolyDivides (zPolyXnMinusOne d) (zPolyXnMinusOne n) := by
  obtain ⟨k, rfl⟩ := hdvd
  cases k with
  | zero => simp [zPolyXnMinusOne]; exact zPolyDivides_zero _
  | succ m =>
    refine ⟨zPolyGeomSum d (m + 1), ?_⟩
    have hmul : zPolyNormalise (zPolyXnMinusOne (d * (m + 1))) =
        zPolyNormalise (zPolyMul (zPolyGeomSum d (m + 1)) (zPolyXnMinusOne d)) := by
      apply zPolyNormalise_eq_of_eval_complex; intro z
      rw [evalZPolyComplex_mul, evalZPolyComplex_xnMinusOne (Nat.mul_pos hd (by omega)),
        evalZPolyComplex_xnMinusOne hd, Nat.mul_comm d (m + 1)]
      exact (evalZPolyComplex_geomSum d (m + 1) z).symm
    simpa [zPolyMul, zPolyNormalise_idemp] using hmul

private theorem qPolyDivides_one_of_monic {g : FmpqPoly} (hmon : qPolyIsMonic g)
    (hdvd : qPolyDivides g [1]) : g = [1] := by
  obtain ⟨q, hq⟩ := hdvd
  have h1 : qPolyNormalise [1] = [1] := by unfold qPolyNormalise; decide
  rw [h1] at hq
  have hlen : g.length ≤ 1 := Classical.byContradiction fun hgt => by
    have hqne : qPolyNormalise q ≠ [] := fun h0 => by
      have := qPoly_normalise_eq_of_eval_complex (p := [1]) (q := []) fun z => by
        rw [hq, qPoly_eval_mul, ← evalQPolyComplex_normalise q, h0]
        change 0 * _ = 0; grind
      rw [h1] at this; simp [qPolyNormalise] at this
    have hq_nz := qPolyIsNormal_last_ne_zero (qPolyNormalise_idemp_pub q).symm hqne
    have hg_nz := qPolyIsNormal_last_ne_zero hmon.1 hmon.2.1
    have hqpos : 1 ≤ (qPolyNormalise q).length := by
      cases h' : qPolyNormalise q with | nil => exact absurd h' hqne | cons _ _ => simp
    let top := (qPolyNormalise q).length + g.length - 2
    have htop_eq : (qPolyMul (qPolyNormalise q) g).getD top 0 =
        (qPolyNormalise q).getD ((qPolyNormalise q).length - 1) 0 * g.getD (g.length - 1) 0 := by
      rw [qPolyMul, qPolyNormalise_getD_pub, qPolyMulRaw_getD_pub]
      rw [polyRatSum_single (fun i => (qPolyNormalise q).getD i 0 * g.getD (top - i) 0)
        (idx := (qPolyNormalise q).length - 1) (by omega)]
      · rw [show top - ((qPolyNormalise q).length - 1) = g.length - 1 by omega]
      · intro i hi hne
        by_cases hilt : i < (qPolyNormalise q).length - 1
        · rw [list_getD_eq_zero_of_le (l := g) (by omega), Rat.mul_zero]
        · rw [list_getD_eq_zero_of_le (l := qPolyNormalise q) (by omega), Rat.zero_mul]
    have hmul_eq : qPolyMul (qPolyNormalise q) g = [1] :=
      qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm h1.symm fun z => by
        rw [hq, qPoly_eval_mul, qPoly_eval_mul, evalQPolyComplex_normalise]
    rw [hmul_eq] at htop_eq
    have h0 : ([1] : FmpqPoly).getD top 0 = 0 := list_getD_eq_zero_of_le (by simp; omega)
    rw [h0] at htop_eq
    rcases Rat.mul_eq_zero.mp htop_eq.symm with h | h
    · exact hq_nz h
    · exact hg_nz h
  cases hg : g with
  | nil => exact absurd hg hmon.2.1
  | cons c cs =>
    cases cs with
    | cons _ _ => rw [hg] at hlen; simp at hlen
    | nil =>
      have hl := hmon.2.2; unfold qPolyLead at hl; rw [← hmon.1, hg] at hl
      have hc1 : c = 1 := by simpa [polyLastD] using hl
      rw [hc1]

private theorem qPolyCoprime_mul_divides {a b h : FmpqPoly}
    (ha : qPolyDivides a h) (hb : qPolyDivides b h)
    (hcop : ∀ d, qPolyDivides d a → qPolyDivides d b → qPolyDivides d [1]) :
    qPolyDivides (qPolyMul a b) h := by
  let res := qPolyXgcdRef a b
  have hsp := qPolyXgcdRef_spec a b
  dsimp only at hsp
  obtain ⟨⟨_, hgmon, hga, hgb, _⟩, _, _, hbez⟩ := hsp
  have hg1 : res.1 = [1] := by
    rcases hgmon with ⟨ha0, hb0, hg0⟩ | hmon
    · exfalso
      have h0 := hcop [] ⟨[], by rw [ha0]; rfl⟩ ⟨[], by rw [hb0]; rfl⟩
      obtain ⟨q, hq⟩ := h0
      have h1 : qPolyNormalise [1] = [1] := by unfold qPolyNormalise; decide
      have h2 : qPolyMul q [] = [] :=
        qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm rfl fun z => by
          rw [qPoly_eval_mul]; change _ * 0 = 0; grind
      rw [h1, h2] at hq; simp at hq
    · exact qPolyDivides_one_of_monic hmon (hcop res.1 hga hgb)
  rw [hg1] at hbez
  obtain ⟨q1, hq1⟩ := ha
  obtain ⟨q2, hq2⟩ := hb
  refine ⟨qPolyAdd (qPolyMul res.2.1 q2) (qPolyMul res.2.2 q1), ?_⟩
  have := qPoly_normalise_eq_of_eval_complex (p := h)
    (q := qPolyMul (qPolyAdd (qPolyMul res.2.1 q2) (qPolyMul res.2.2 q1)) (qPolyMul a b))
    fun z => by
      have e1 := congrArg (fun p => evalQPolyComplex p z) hq1
      have e2 := congrArg (fun p => evalQPolyComplex p z) hq2
      have eb := congrArg (fun p => evalQPolyComplex p z) hbez
      simp only [evalQPolyComplex_normalise, qPoly_eval_add, qPoly_eval_mul] at e1 e2 eb ⊢
      have hone : evalQPolyComplex [1] z = 1 := by change (1 : CComplex) + z * 0 = 1; grind
      rw [hone] at eb
      have hmul : evalQPolyComplex h z = evalQPolyComplex h z * 1 := by grind
      rw [hmul, ← eb]
      have hexp : evalQPolyComplex h z * (evalQPolyComplex res.2.1 z * evalQPolyComplex a z +
          evalQPolyComplex res.2.2 z * evalQPolyComplex b z) =
          evalQPolyComplex res.2.1 z * evalQPolyComplex h z * evalQPolyComplex a z +
          evalQPolyComplex res.2.2 z * evalQPolyComplex h z * evalQPolyComplex b z := by grind
      rw [hexp, show evalQPolyComplex res.2.1 z * evalQPolyComplex h z * evalQPolyComplex a z =
          evalQPolyComplex res.2.1 z * (evalQPolyComplex q2 z * evalQPolyComplex b z) *
            evalQPolyComplex a z by rw [e2],
        show evalQPolyComplex res.2.2 z * evalQPolyComplex h z * evalQPolyComplex b z =
          evalQPolyComplex res.2.2 z * (evalQPolyComplex q1 z * evalQPolyComplex a z) *
            evalQPolyComplex b z by rw [e1]]
      grind
  simpa [qPolyMul, qPolyNormalise_idemp_pub] using this

private theorem qPoly_xnMinusOne_squarefree {n : Nat} (hn : 1 ≤ n) {d : FmpqPoly}
    (hdvd : qPolyDivides (qPolyMul d d) (zPolyToQ (zPolyXnMinusOne n))) :
    qPolyDivides d [1] := by
  let f := zPolyToQ (zPolyXnMinusOne n)
  obtain ⟨q, hq⟩ := hdvd
  have hf_norm : qPolyNormalise f = f := by
    rw [zPolyToQ_normalise, ← (zPolyIsMonic_xnMinusOne hn).1]
  rw [hf_norm] at hq
  have hderiv_f : qPolyDeriv f = List.replicate (n - 1) 0 ++ [(n : Rat)] := by
    cases n with
    | zero => omega
    | succ k =>
      have h1 : qPolyNormalise (qPolyDeriv f) =
          qPolyNormalise (List.replicate k 0 ++ [(k + 1 : Rat)])
          := by
        apply qPolyNormalise_eq_of_getD; intro i
        rw [qPolyDeriv_getD]
        have hf_get : f.getD (i + 1) 0 = if i = k then 1 else 0 := by
          dsimp only [f, zPolyToQ, zPolyXnMinusOne]
          by_cases hi : i < k
          · have hne : i ≠ k := by omega
            simp only [hne, ↓reduceIte, List.map_cons, List.getD_cons_succ]
            rw [list_getD_lt (by simp; omega), List.getElem_map,
              List.getElem_append_left (by simp; omega), List.getElem_replicate]; rfl
          · by_cases he : i = k
            · subst he; simp only [↓reduceIte, List.map_cons, List.getD_cons_succ]
              rw [list_getD_lt (by simp), List.getElem_map,
                List.getElem_append_right (by simp)]; simp
            · simp only [he, ↓reduceIte, List.map_cons, List.getD_cons_succ]
              rw [list_getD_eq_zero_of_le (by simp; omega)]
        rw [hf_get]
        by_cases he : i = k
        · subst he; simp only [↓reduceIte, Rat.mul_one]
          rw [list_getD_lt (by simp), List.getElem_append_right (by simp)]; simp
        · simp only [he, ↓reduceIte, Rat.mul_zero]
          by_cases hi : i < k
          · rw [list_getD_lt (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_replicate]
          · rw [list_getD_eq_zero_of_le (by simp; omega)]
      have hnorm_l : qPolyIsNormal (qPolyDeriv f) := by
        cases hf_c : f with | nil => rfl | cons _ _ => exact (qPolyNormalise_idemp_pub _).symm
      have hnorm_r : qPolyIsNormal (List.replicate k 0 ++ [(k + 1 : Rat)]) := by
        have hne : (k + 1 : Rat) ≠ 0 := by
          have hp : (0 : Rat) < ((k + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos k)
          rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at hp
          exact Rat.ne_of_gt hp
        have hrep_norm : ∀ (r : Nat) (c : Rat), c ≠ 0 →
            qPolyNormalise (List.replicate r 0 ++ [c]) = List.replicate r 0 ++ [c] := by
          intro r c hc; induction r with
          | zero => simp [qPolyNormalise, hc]
          | succ t iht =>
            simp only [List.replicate_succ, List.cons_append, qPolyNormalise, iht]
            cases ht : List.replicate t (0 : Rat) ++ [c] with
            | nil => exfalso; have := congrArg List.length ht; simp at this
            | cons _ _ => rfl
        exact (hrep_norm k (k + 1 : Rat) hne).symm
      rw [← hnorm_l, ← hnorm_r] at h1
      simpa [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] using h1
  have hd_f : qPolyDivides d f := ⟨qPolyMul q d, by
    rw [hf_norm, hq]
    exact qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm
      (qPolyNormalise_idemp_pub _).symm fun z => by
        rw [qPoly_eval_mul, qPoly_eval_mul, qPoly_eval_mul, qPoly_eval_mul]; grind⟩
  have hd_df : qPolyDivides d (qPolyDeriv f) := by
    rw [hq, qPolyDeriv_mul, qPolyDeriv_mul]
    exact qPolyDivides_add
      (qPolyDivides_mul_left (qPolyDeriv q) ⟨d, by unfold qPolyMul; rw [qPolyNormalise_idemp_pub]⟩)
      (qPolyDivides_mul_left q (qPolyDivides_add
        ⟨qPolyDeriv d, by unfold qPolyMul; rw [qPolyNormalise_idemp_pub]⟩
        ⟨qPolyDeriv d, qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm
          (qPolyNormalise_idemp_pub _).symm fun z => by
            rw [evalQPolyComplex_normalise, qPoly_eval_mul, qPoly_eval_mul]; grind⟩))
  -- Explicit Bezout: `[0, 1/n] * qPolyDeriv f - f = [1]`
  have hbez : qPolySub (qPolyMul [0, 1 / (n : Rat)] (qPolyDeriv f)) f = [1] := by
    have hn_ne : (n : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hn)
    have hnorm1 : qPolyIsNormal [1] := by unfold qPolyIsNormal qPolyNormalise; decide
    exact qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm hnorm1 fun z => by
      rw [qPoly_eval_sub, qPoly_eval_mul, hderiv_f]
      have hfC : evalQPolyComplex f z = z ^ n - 1 := by
        rw [← evalZPolyComplex_eq_evalQPolyComplex]; exact evalZPolyComplex_xnMinusOne hn z
      have hdfC : evalQPolyComplex (List.replicate (n - 1) 0 ++ [(n : Rat)]) z =
          CComplex.ofRat (n : Rat) * z ^ (n - 1) := by
        have hrep : ∀ k : Nat, evalQPolyComplex (List.replicate k 0 ++ [(n : Rat)]) z =
            CComplex.ofRat (n : Rat) * z ^ k := by
          intro k; induction k with
          | zero => change CComplex.ofRat (n : Rat) + z * 0 = CComplex.ofRat (n : Rat) * 1; grind
          | succ t iht =>
            simp only [List.replicate_succ, List.cons_append]
            change (0 : CComplex) + z * evalQPolyComplex (List.replicate t 0 ++ [(n : Rat)]) z =
              CComplex.ofRat (n : Rat) * (z * z ^ t)
            rw [iht]; grind
        exact hrep (n - 1)
      have hxC : evalQPolyComplex [0, 1 / (n : Rat)] z = CComplex.ofRat (1 / (n : Rat)) * z := by
        change (0 : CComplex) + z * (CComplex.ofRat (1 / (n : Rat)) + z * 0) = _; grind
      have hinv : CComplex.ofRat (1 / (n : Rat)) * CComplex.ofRat (n : Rat) = 1 := by
        rw [← CComplex.ofRat_mul_grind, Rat.div_mul_cancel hn_ne]; rfl
      have hzn : z * z ^ (n - 1) = z ^ n := by
        cases n with | zero => omega | succ m => rfl
      rw [hfC, hdfC, hxC]
      have hprod : (CComplex.ofRat (1 / (n : Rat)) * z) *
          (CComplex.ofRat (n : Rat) * z ^ (n - 1)) =
          (CComplex.ofRat (1 / (n : Rat)) * CComplex.ofRat (n : Rat)) * (z * z ^ (n - 1)) := by
        grind
      rw [hprod, hinv, hzn]; change 1 * z ^ n - (z ^ n - 1) = 1 + z * 0; grind
  rw [← hbez]
  exact qPolyDivides_sub (qPolyDivides_mul_left _ hd_df) hd_f

private theorem qPolyDivides_xnMinusOne_gcd : ∀ (s a b : Nat), a + b ≤ s → 1 ≤ a → 1 ≤ b →
    ∀ d : FmpqPoly,
      qPolyDivides d (zPolyToQ (zPolyXnMinusOne a)) →
      qPolyDivides d (zPolyToQ (zPolyXnMinusOne b)) →
      qPolyDivides d (zPolyToQ (zPolyXnMinusOne (Nat.gcd a b))) := by
  intro s; induction s with
  | zero => intro a b h ha; omega
  | succ t ih =>
    intro a b hab ha hb d hda hdb
    by_cases heq : a = b
    · subst heq; rwa [Nat.gcd_self]
    · have hstep : ∀ x y : Nat, y < x → 1 ≤ y →
          qPolyDivides d (zPolyToQ (zPolyXnMinusOne x)) →
          qPolyDivides d (zPolyToQ (zPolyXnMinusOne y)) →
          qPolyDivides d (zPolyToQ (zPolyXnMinusOne (x - y))) := by
        intro x y hlt hy hdx hdy
        have hx : 1 ≤ x := by omega
        have hrel : zPolySub (zPolyXnMinusOne x)
            (zPolyMul (zPolyShift (x - y) [1]) (zPolyXnMinusOne y)) = zPolyXnMinusOne (x - y) := by
          have h1 := zPolyNormalise_eq_of_eval_complex
            (a := zPolySub (zPolyXnMinusOne x)
              (zPolyMul (zPolyShift (x - y) [1]) (zPolyXnMinusOne y)))
            (b := zPolyXnMinusOne (x - y)) fun z => by
              rw [evalZPolyComplex_sub, evalZPolyComplex_mul, evalZPolyComplex_shift,
                show [1] = zPolyOne from rfl, evalZPolyComplex_one,
                evalZPolyComplex_xnMinusOne hx, evalZPolyComplex_xnMinusOne hy,
                evalZPolyComplex_xnMinusOne (by omega)]
              have hpow : z ^ (x - y) * z ^ y = z ^ x := by
                have hadd : ∀ u v : Nat, z ^ u * z ^ v = z ^ (u + v) := by
                  intro u v; induction u with
                  | zero => rw [Nat.zero_add]; change 1 * z ^ v = _; grind
                  | succ k ihk =>
                    rw [Nat.succ_add]; change (z * z ^ k) * z ^ v = z * z ^ (k + v)
                    rw [← ihk]; grind
                rw [hadd, Nat.sub_add_cancel (by omega)]
              have hexp : z ^ (x - y) * 1 * (z ^ y - 1) = z ^ (x - y) * z ^ y - z ^ (x - y) := by
                grind
              rw [hexp, hpow]; grind
          rw [← (zPolyIsMonic_xnMinusOne (by omega)).1] at h1
          simpa [zPolySub, zPolyAdd, zPolyNormalise_idemp] using h1
        have hqsub := qPolyDivides_sub hdx
          (qPolyDivides_mul_left (zPolyToQ (zPolyShift (x - y) [1])) hdy)
        obtain ⟨q, hq⟩ := hqsub
        refine ⟨q, ?_⟩
        have hconv : qPolySub (zPolyToQ (zPolyXnMinusOne x))
            (qPolyMul (zPolyToQ (zPolyShift (x - y) [1])) (zPolyToQ (zPolyXnMinusOne y))) =
            zPolyToQ (zPolyXnMinusOne (x - y)) := by
          have hnormR : qPolyIsNormal (zPolyToQ (zPolyXnMinusOne (x - y))) := by
            unfold qPolyIsNormal; rw [zPolyToQ_normalise, ← (zPolyIsMonic_xnMinusOne (by omega)).1]
          exact qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm hnormR fun z => by
            rw [qPoly_eval_sub, qPoly_eval_mul,
              ← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyComplex_eq_evalQPolyComplex,
              ← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyComplex_eq_evalQPolyComplex,
              ← hrel, evalZPolyComplex_sub, evalZPolyComplex_mul]
        rwa [hconv] at hq
      have hgcd_sub : ∀ x y : Nat, y ≤ x → Nat.gcd x y = Nat.gcd (x - y) y := by
        intro x y hle
        apply Nat.dvd_antisymm
        · exact Nat.dvd_gcd ((Nat.dvd_sub_iff_left hle (Nat.gcd_dvd_right x y)).mpr
            (Nat.gcd_dvd_left x y)) (Nat.gcd_dvd_right x y)
        · exact Nat.dvd_gcd (by
            have h1 := Nat.dvd_add (Nat.gcd_dvd_left (x - y) y) (Nat.gcd_dvd_right (x - y) y)
            rwa [Nat.sub_add_cancel hle] at h1) (Nat.gcd_dvd_right (x - y) y)
      by_cases hlt : b < a
      · rw [hgcd_sub a b (by omega)]
        exact ih (a - b) b (by omega) (by omega) hb d (hstep a b hlt hb hda hdb) hdb
      · have hlt' : a < b := by omega
        rw [Nat.gcd_comm a b, hgcd_sub b a (by omega)]
        exact ih (b - a) a (by omega) (by omega) ha d (hstep b a hlt' ha hdb hda) hda

/-- Canonical cyclotomic polynomial `Φ_n(x) ∈ Z[x]` defined by strong recursion. -/
@[expose] public def cyclotomicPhi (n : Nat) : FmpzPoly :=
  if n = 0 then zPolyOne
  else
    let prodProper := zPolyDivisorProdAux (fun d => if d < n then cyclotomicPhi d else zPolyOne)
      n (n - 1)
    (zPolyMonicDiv (zPolyXnMinusOne n) prodProper).1
termination_by n

private theorem divisorProdAux_congr {f g : Nat → FmpzPoly} {n k : Nat}
    (h : ∀ d, 1 ≤ d → d ≤ k → n % d = 0 → f d = g d) :
    zPolyDivisorProdAux f n k = zPolyDivisorProdAux g n k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [zPolyDivisorProdAux]
    split
    · rename_i hdvd
      rw [h (m + 1) (by omega) (by omega) hdvd, ih fun d h1 h2 h3 => h d h1 (by omega) h3]
    · exact ih fun d h1 h2 h3 => h d h1 (by omega) h3

private theorem divisorProdAux_monic {f : Nat → FmpzPoly} {n k : Nat}
    (h : ∀ d, 1 ≤ d → d ≤ k → n % d = 0 → zPolyIsMonic (f d)) :
    zPolyIsMonic (zPolyDivisorProdAux f n k) := by
  induction k with
  | zero => exact ⟨rfl, by simp [zPolyDivisorProdAux, zPolyOne], rfl⟩
  | succ m ih =>
    simp only [zPolyDivisorProdAux]
    split
    · rename_i hdvd
      exact zPolyIsMonic_mul (h (m + 1) (by omega) (by omega) hdvd)
        (ih fun d h1 h2 h3 => h d h1 (by omega) h3)
    · exact ih fun d h1 h2 h3 => h d h1 (by omega) h3

private theorem divisorProdAux_dvd_of_mem {f : Nat → FmpzPoly} {n k d : Nat}
    (hd1 : 1 ≤ d) (hdk : d ≤ k) (hdvd : n % d = 0) :
    zPolyDivides (f d) (zPolyDivisorProdAux f n k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [zPolyDivisorProdAux]
    by_cases he : d = m + 1
    · subst he; simp only [hdvd, ↓reduceIte]
      rw [zPolyMul_comm]; exact zPolyDivides_mul_left _ (zPolyDivides_refl _)
    · split
      · exact zPolyDivides_mul_left _ (ih (by omega))
      · exact ih (by omega)

/-- Filtered product `∏_{1 ≤ d ≤ k, P d} f d` in `Z[x]`. -/
private def zPolyFilterProd (f : Nat → FmpzPoly) (P : Nat → Bool) : Nat → FmpzPoly
  | 0 => zPolyOne
  | k + 1 =>
    let rest := zPolyFilterProd f P k
    if P (k + 1) then zPolyMul (f (k + 1)) rest else rest

private theorem zPolyDivisorProdAux_eq_filter (f : Nat → FmpzPoly) (n k : Nat) :
    zPolyDivisorProdAux f n k = zPolyFilterProd f (fun d => decide (n % d = 0)) k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [zPolyDivisorProdAux, zPolyFilterProd, ih]
    by_cases h : n % (m + 1) = 0 <;> simp [h]

private theorem zPolyFilterProd_congr {f g : Nat → FmpzPoly} {P Q : Nat → Bool} {k : Nat}
    (hp : ∀ d, 1 ≤ d → d ≤ k → P d = Q d)
    (hf : ∀ d, 1 ≤ d → d ≤ k → P d = true → zPolyNormalise (f d) = zPolyNormalise (g d)) :
    zPolyFilterProd f P k = zPolyFilterProd g Q k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [zPolyFilterProd]
    rw [← hp (m + 1) (by omega) (by omega)]
    cases hpm : P (m + 1) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun d h1 h2 => hp d h1 (by omega)) (fun d h1 h2 h3 => hf d h1 (by omega) h3)
    | true =>
      simp only [↓reduceIte]
      rw [← zPolyMul_normalise_left (f (m + 1)), hf (m + 1) (by omega) (by omega) hpm,
        zPolyMul_normalise_left,
        ih (fun d h1 h2 => hp d h1 (by omega)) (fun d h1 h2 h3 => hf d h1 (by omega) h3)]

private theorem zPolyFilterProd_split (f : Nat → FmpzPoly) (P Q : Nat → Bool) (k : Nat) :
    zPolyFilterProd f P k =
      zPolyMul (zPolyFilterProd f (fun d => P d && Q d) k)
        (zPolyFilterProd f (fun d => P d && !Q d) k) := by
  induction k with
  | zero => simp [zPolyFilterProd, zPolyMul_one]; rfl
  | succ m ih =>
    simp only [zPolyFilterProd]
    by_cases hpm : P (m + 1) = true <;> by_cases hqm : Q (m + 1) = true <;>
      simp only [hpm, hqm, Bool.and_true, Bool.and_false,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · rw [ih, zPolyMul_assoc]
    · rw [ih, zPolyMul_comm (f (m + 1)), zPolyMul_assoc, zPolyMul_comm _ (f (m + 1)),
        ← zPolyMul_assoc, zPolyMul_comm (zPolyFilterProd f (fun d => P d && Q d) m)]
    · exact ih
    · exact ih

private theorem zPolyFilterProd_extend_zero (f : Nat → FmpzPoly) (P : Nat → Bool)
    {a b : Nat} (hab : a ≤ b) (hz : ∀ d, a < d → d ≤ b → P d = false) :
    zPolyFilterProd f P b = zPolyFilterProd f P a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases ham : a ≤ m
    · simp only [zPolyFilterProd, hz (m + 1) (by omega) (by omega), Bool.false_eq_true, ↓reduceIte]
      exact ih ham (fun d h1 h2 => hz d h1 (by omega))
    · have : m + 1 = a := by omega
      rw [this]

private theorem zPolyFilterProd_inflate (f : Nat → FmpzPoly) (P : Nat → Bool) (k : Nat)
    {n : Nat} (hn : 1 ≤ n) :
    zPolyInflate (zPolyFilterProd f P k) n = zPolyFilterProd (fun d => zPolyInflate (f d) n) P k :=
  by
    induction k with
    | zero =>
      simp only [zPolyFilterProd, zPolyInflate, zPolyOne]
      cases n with
      | zero => omega
      | succ m => cases m with
        | zero => rfl
        | succ g => rfl
    | succ m ih =>
      simp only [zPolyFilterProd]
      split
      · rw [zPolyInflate_mul _ _ hn, ih]
      · exact ih

private theorem zPolyFilterProd_mul_const_index (f : Nat → FmpzPoly) (P : Nat → Bool)
    {p m : Nat} (hp : 1 ≤ p) :
    zPolyFilterProd (fun d => f (p * d)) P m =
      zPolyFilterProd f (fun d => decide (d % p = 0) && P (d / p)) (p * m) := by
  induction m with
  | zero => simp [zPolyFilterProd]
  | succ k ih =>
    have hstep : p * (k + 1) = p * k + p := Nat.mul_succ p k
    rw [hstep]
    have hgap : ∀ r : Nat, r < p →
        zPolyFilterProd f (fun d => decide (d % p = 0) && P (d / p)) (p * k + r) =
          zPolyFilterProd f (fun d => decide (d % p = 0) && P (d / p)) (p * k) := by
      intro r hr
      apply zPolyFilterProd_extend_zero _ _ (by omega)
      intro d hd1 hd2
      have hmod : d % p ≠ 0 := by
        have h1 : d = p * k + (d - p * k) := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
      simp [hmod]
    have hlast : p * k + p = (p * k + (p - 1)) + 1 := by omega
    have hmod0 : ((p * k + (p - 1)) + 1) % p = 0 := by
      rw [← hlast, ← hstep]; exact Nat.mul_mod_right p (k + 1)
    have hdiv : ((p * k + (p - 1)) + 1) / p = k + 1 := by
      rw [← hlast, ← hstep]; exact Nat.mul_div_right (k + 1) hp
    have hrhs : zPolyFilterProd f (fun d => decide (d % p = 0) && P (d / p)) (p * k + p) =
        if P (k + 1) = true then
          zPolyMul (f (p * (k + 1)))
            (zPolyFilterProd f (fun d => decide (d % p = 0) && P (d / p)) (p * k))
        else zPolyFilterProd f (fun d => decide (d % p = 0) && P (d / p)) (p * k) := by
      rw [hlast]; rw [zPolyFilterProd]
      rw [hgap (p - 1) (by omega), hmod0, hdiv, ← hlast, ← hstep]
      simp only [decide_true, Bool.true_and]
    rw [hrhs, ← ih]; simp only [zPolyFilterProd]

private theorem divisorProdAux_dvd_sub {f : Nat → FmpzPoly} {a b k : Nat}
    (ha : 1 ≤ a) (hab : a ∣ b) (hak : a ≤ k) :
    zPolyDivides (zPolyDivisorProdAux f a a) (zPolyDivisorProdAux f b k) := by
  rw [zPolyDivisorProdAux_eq_filter, zPolyDivisorProdAux_eq_filter]
  rw [zPolyFilterProd_split f (fun d => decide (b % d = 0)) (fun d => decide (a % d = 0)) k]
  have heq : zPolyFilterProd f (fun d => decide (b % d = 0) && decide (a % d = 0)) k =
      zPolyFilterProd f (fun d => decide (a % d = 0)) a := by
    rw [zPolyFilterProd_extend_zero _ _ hak (fun d hd1 _ => by
      have : a % d ≠ 0 := by rw [Nat.mod_eq_of_lt hd1]; omega
      simp [this])]
    apply zPolyFilterProd_congr _ (fun _ _ _ _ => rfl)
    intro d hd1 hda
    by_cases hda0 : a % d = 0
    · have hdb0 : b % d = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hda0) hab)
      simp [hda0, hdb0]
    · simp [hda0]
  rw [heq, zPolyMul_comm]
  exact zPolyDivides_mul_left _ (zPolyDivides_refl _)

private theorem qPolyFilterProd_divides {f : Nat → FmpzPoly} {P : Nat → Bool} {h : FmpqPoly}
    (k : Nat)
    (hdvd : ∀ d, 1 ≤ d → d ≤ k → P d = true → qPolyDivides (zPolyToQ (f d)) h)
    (hcop : ∀ a b, 1 ≤ a → a < b → b ≤ k → P a = true → P b = true →
      ∀ g, qPolyDivides g (zPolyToQ (f a)) → qPolyDivides g (zPolyToQ (f b)) →
        qPolyDivides g [1]) :
    qPolyDivides (zPolyToQ (zPolyFilterProd f P k)) h := by
  induction k with
  | zero =>
    simp only [zPolyFilterProd, zPolyOne, zPolyToQ, List.map_cons, List.map_nil]
    refine ⟨h, ?_⟩
    have := qPoly_normalise_eq_of_eval_complex (p := h) (q := qPolyMul h [1]) fun z => by
      rw [evalQPolyComplex_mul]; change _ = _ * (1 + z * 0); grind
    simpa [qPolyMul, qPolyNormalise_idemp_pub] using this
  | succ m ih =>
    simp only [zPolyFilterProd]
    cases hpm : P (m + 1) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun d h1 h2 h3 => hdvd d h1 (by omega) h3)
        (fun a b h1 h2 h3 h4 h5 => hcop a b h1 h2 (by omega) h4 h5)
    | true =>
      simp only [↓reduceIte]
      have h1 := hdvd (m + 1) (by omega) (by omega) hpm
      have h2 := ih (fun d h1' h2' h3' => hdvd d h1' (by omega) h3')
        (fun a b h1' h2' h3' h4' h5' => hcop a b h1' h2' (by omega) h4' h5')
      have hprod_cop : ∀ g, qPolyDivides g (zPolyToQ (f (m + 1))) →
          qPolyDivides g (zPolyToQ (zPolyFilterProd f P m)) → qPolyDivides g [1] := by
        intro g hg1 hg2
        suffices ∀ t, t ≤ m → qPolyDivides g (zPolyToQ (zPolyFilterProd f P t)) →
            qPolyDivides g [1] from this m (Nat.le_refl m) hg2
        intro t; induction t with
        | zero =>
          intro _ h0
          simpa [zPolyFilterProd, zPolyOne, zPolyToQ] using h0
        | succ r ihr =>
          intro hrm hgr
          simp only [zPolyFilterProd] at hgr
          cases hpr : P (r + 1) with
          | false =>
            simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hgr
            exact ihr (by omega) hgr
          | true =>
            simp only [hpr, ↓reduceIte] at hgr
            -- `g | f(r+1) * rest` and `gcd(g, f(r+1)) = 1` (since `g | f(m+1)`) -> `g | rest`
            let res := qPolyXgcdRef (zPolyToQ (f (r + 1))) g
            have hsp := qPolyXgcdRef_spec (zPolyToQ (f (r + 1))) g
            dsimp only at hsp
            obtain ⟨⟨_, hmon, hga, hgb, _⟩, _, _, hbez⟩ := hsp
            have hgcd1 : res.1 = [1] := by
              rcases hmon with ⟨_, _, hres0⟩ | hm
              · exfalso
                have h00 := hcop (r + 1) (m + 1) (by omega) (by omega) (by omega) hpr hpm
                  res.1 hga (qPolyDivides_trans hgb hg1)
                obtain ⟨q0, hq0⟩ := h00
                rw [hres0] at hq0
                have h1n : qPolyNormalise [1] = [1] := by unfold qPolyNormalise; decide
                rw [h1n] at hq0
                have hz : qPolyMul q0 [] = [] :=
                  qPoly_eq_of_normal_eval (qPolyNormalise_idemp_pub _).symm rfl fun z => by
                    rw [qPoly_eval_mul]; change _ * 0 = 0; grind
                rw [hz] at hq0; simp at hq0
              · exact qPolyDivides_one_of_monic hm (hcop (r + 1) (m + 1) (by omega) (by omega)
                  (by omega) hpr hpm res.1 hga (qPolyDivides_trans hgb hg1))
            rw [hgcd1] at hbez
            -- `rest = rest * (s*f(r+1) + t*g) = s*(f(r+1)*rest) + (t*rest)*g`, both div by `g`!
            have hmul_toQ : zPolyToQ (zPolyMul (f (r + 1)) (zPolyFilterProd f P r)) =
                qPolyMul (zPolyToQ (f (r + 1))) (zPolyToQ (zPolyFilterProd f P r)) := by
              have hnormL :
                  qPolyIsNormal (zPolyToQ (zPolyMul (f (r + 1)) (zPolyFilterProd f P r))) := by
                unfold qPolyIsNormal; rw [zPolyToQ_normalise]
                unfold zPolyMul; rw [zPolyNormalise_idemp]
              exact qPoly_eq_of_normal_eval hnormL (qPolyNormalise_idemp_pub _).symm fun z => by
                rw [← evalZPolyComplex_eq_evalQPolyComplex, evalZPolyComplex_mul,
                  qPoly_eval_mul, evalZPolyComplex_eq_evalQPolyComplex,
                  evalZPolyComplex_eq_evalQPolyComplex]
            rw [hmul_toQ] at hgr
            have hg_rest : qPolyDivides g (zPolyToQ (zPolyFilterProd f P r)) := by
              obtain ⟨q', hq'⟩ := hgr
              refine ⟨qPolyAdd (qPolyMul res.2.1 q')
                (qPolyMul res.2.2 (zPolyToQ (zPolyFilterProd f P r))), ?_⟩
              have := qPoly_normalise_eq_of_eval_complex
                (p := zPolyToQ (zPolyFilterProd f P r))
                (q := qPolyMul (qPolyAdd (qPolyMul res.2.1 q')
                  (qPolyMul res.2.2 (zPolyToQ (zPolyFilterProd f P r)))) g) fun z => by
                  have eb := congrArg (fun p => evalQPolyComplex p z) hbez
                  have eq' := congrArg (fun p => evalQPolyComplex p z) hq'
                  simp only [evalQPolyComplex_normalise, qPoly_eval_add,
                    qPoly_eval_mul] at eb eq' ⊢
                  have h1c : evalQPolyComplex [1] z = 1 := by
                    change (1 : CComplex) + z * 0 = 1; grind
                  rw [h1c] at eb
                  have hstep : evalQPolyComplex (zPolyToQ (zPolyFilterProd f P r)) z =
                      evalQPolyComplex (zPolyToQ (zPolyFilterProd f P r)) z * 1 := by grind
                  rw [hstep, ← eb]
                  have hexp : evalQPolyComplex (zPolyToQ (zPolyFilterProd f P r)) z *
                      (evalQPolyComplex res.2.1 z * evalQPolyComplex (zPolyToQ (f (r + 1))) z +
                       evalQPolyComplex res.2.2 z * evalQPolyComplex g z) =
                      evalQPolyComplex res.2.1 z *
                        (evalQPolyComplex (zPolyToQ (f (r + 1))) z *
                          evalQPolyComplex (zPolyToQ (zPolyFilterProd f P r)) z) +
                      evalQPolyComplex res.2.2 z *
                        evalQPolyComplex (zPolyToQ (zPolyFilterProd f P r)) z *
                        evalQPolyComplex g z := by grind
                  rw [hexp, eq']; grind
              simpa [qPolyMul, qPolyNormalise_idemp_pub] using this
            exact ihr (by omega) hg_rest
      have hcomb := qPolyCoprime_mul_divides h1 h2 hprod_cop
      have hmul_toQ : zPolyToQ (zPolyMul (f (m + 1)) (zPolyFilterProd f P m)) =
          qPolyMul (zPolyToQ (f (m + 1))) (zPolyToQ (zPolyFilterProd f P m)) := by
        have hnormL : qPolyIsNormal (zPolyToQ (zPolyMul (f (m + 1)) (zPolyFilterProd f P m))) := by
          unfold qPolyIsNormal; rw [zPolyToQ_normalise]; unfold zPolyMul; rw [zPolyNormalise_idemp]
        exact qPoly_eq_of_normal_eval hnormL (qPolyNormalise_idemp_pub _).symm fun z => by
          rw [← evalZPolyComplex_eq_evalQPolyComplex, evalZPolyComplex_mul,
            qPoly_eval_mul, evalZPolyComplex_eq_evalQPolyComplex,
            evalZPolyComplex_eq_evalQPolyComplex]
      rwa [hmul_toQ]

/-- **Cyclotomic Polynomial Family Existence (`cyclotomicPhi_props`):**
For every `n ≥ 1`, `cyclotomicPhi n` is monic, `∏_{d | n} Φ_d(x) = x^n - 1`, and `Φ_a, Φ_n` are
pairwise coprime in `Q[x]` for all `1 ≤ a < n`! -/
public theorem cyclotomicPhi_props : ∀ n : Nat, 1 ≤ n →
    zPolyIsMonic (cyclotomicPhi n) ∧
    zPolyDivisorProd cyclotomicPhi n = zPolyXnMinusOne n ∧
    (∀ a, 1 ≤ a → a < n → ∀ d,
      qPolyDivides d (zPolyToQ (cyclotomicPhi a)) →
      qPolyDivides d (zPolyToQ (cyclotomicPhi n)) → qPolyDivides d [1]) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    let prodP :=
      zPolyDivisorProdAux (fun d => if d < m then cyclotomicPhi d else zPolyOne) m (m - 1)
    have hprod_eq : prodP = zPolyDivisorProdAux cyclotomicPhi m (m - 1) :=
      divisorProdAux_congr fun d _ hd _ => by simp [show d < m by omega]
    have hprod_monic : zPolyIsMonic prodP := by
      rw [hprod_eq]
      exact divisorProdAux_monic fun d hd1 hdm _ => (ih d (by omega) hd1).1
    have hprod_dvd_q : qPolyDivides (zPolyToQ prodP) (zPolyToQ (zPolyXnMinusOne m)) := by
      rw [hprod_eq, zPolyDivisorProdAux_eq_filter]
      apply qPolyFilterProd_divides (m - 1)
      · intro d hd1 hdm hmd
        have hdvd_nat : d ∣ m := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hmd)
        have h1 : zPolyDivides (cyclotomicPhi d) (zPolyXnMinusOne d) := by
          rw [← (ih d (by omega) hd1).2.1]
          exact divisorProdAux_dvd_of_mem hd1 (Nat.le_refl d) (Nat.mod_self d)
        exact qPolyDivides_of_zPolyDivides (zPolyDivides_trans h1
          (zPolyDivides_xnMinusOne_of_dvd hd1 hdvd_nat))
      · intro a b ha1 hab hbm _ _ g hga hgb
        exact (ih b (by omega) (by omega)).2.2 a ha1 hab g hga hgb
    have hprod_dvd : zPolyDivides prodP (zPolyXnMinusOne m) :=
      zPolyDivides_of_monic_qPolyDivides hprod_monic hprod_dvd_q
    have hphi_eq : cyclotomicPhi m = (zPolyMonicDiv (zPolyXnMinusOne m) prodP).1 := by
      unfold cyclotomicPhi; simp [show m ≠ 0 by omega]; rfl
    have hdiv_sp := zPolyMonicDiv_spec (a := zPolyXnMinusOne m) hprod_monic
    obtain ⟨hqnorm, hrnorm, hrlt, hdeq⟩ := hdiv_sp
    have hr0 : (zPolyMonicDiv (zPolyXnMinusOne m) prodP).2 = [] := by
      obtain ⟨q', hq'⟩ := hprod_dvd
      rw [hq'] at hdeq
      exact Classical.byContradiction fun hrne => by
        have hsub : zPolyMul (zPolySub q' (zPolyMonicDiv (zPolyXnMinusOne m) prodP).1) prodP =
            (zPolyMonicDiv (zPolyXnMinusOne m) prodP).2 := by
          have := zPolyNormalise_eq_of_eval_complex
            (a := zPolyMul (zPolySub q' (zPolyMonicDiv (zPolyXnMinusOne m) prodP).1) prodP)
            (b := (zPolyMonicDiv (zPolyXnMinusOne m) prodP).2) fun z => by
              have he := congrArg (fun p => evalZPolyComplex p z) hdeq
              simp only [evalZPolyComplex_mul, evalZPolyComplex_add, evalZPolyComplex_sub] at he ⊢
              grind
          rw [← hrnorm] at this
          simpa [zPolyMul, zPolyNormalise_idemp] using this
        have hqsub_ne : zPolySub q' (zPolyMonicDiv (zPolyXnMinusOne m) prodP).1 ≠ [] := fun h0 => by
          rw [h0, zPolyZero_mul] at hsub; exact hrne hsub.symm
        have hqsub_norm : zPolyIsNormal (zPolySub q' (zPolyMonicDiv (zPolyXnMinusOne m) prodP).1) :=
          zPolyIsNormal_normalise _
        have hml1 := (zPolyMul_lead_length hqsub_norm hprod_monic.1 hqsub_ne hprod_monic.2.1).1
        rw [hsub] at hml1
        have h1 : 1 ≤ (zPolySub q' (zPolyMonicDiv (zPolyXnMinusOne m) prodP).1).length := by
          cases h' : zPolySub q' (zPolyMonicDiv (zPolyXnMinusOne m) prodP).1 with
          | nil => exact absurd h' hqsub_ne
          | cons _ _ => simp
        rcases hrlt with h0 | hlt
        · exact hrne h0
        · omega
    rw [hr0, zPolyAdd_zero, ← (zPolyIsMonic_xnMinusOne hm).1] at hdeq
    unfold zPolyMul at hdeq; rw [zPolyNormalise_idemp] at hdeq
    change zPolyXnMinusOne m = zPolyMul (zPolyMonicDiv (zPolyXnMinusOne m) prodP).1 prodP at hdeq
    have hmul_eq : zPolyMul (cyclotomicPhi m) prodP = zPolyXnMinusOne m := by
      rw [hphi_eq]; exact hdeq.symm
    have hphi_ne : cyclotomicPhi m ≠ [] := fun h0 => by
      rw [h0, zPolyZero_mul] at hmul_eq
      exact (zPolyIsMonic_xnMinusOne hm).2.1 hmul_eq.symm
    have hphi_norm : zPolyIsNormal (cyclotomicPhi m) := hphi_eq ▸ hqnorm
    have hml := zPolyMul_lead_length hphi_norm hprod_monic.1 hphi_ne hprod_monic.2.1
    rw [hmul_eq, (zPolyIsMonic_xnMinusOne hm).2.2, hprod_monic.2.2, Int.mul_one] at hml
    have hphi_monic : zPolyIsMonic (cyclotomicPhi m) := ⟨hphi_norm, hphi_ne, hml.2.symm⟩
    have hdp : zPolyDivisorProd cyclotomicPhi m = zPolyXnMinusOne m := by
      unfold zPolyDivisorProd
      cases hm_eq : m with
      | zero => omega
      | succ k =>
        simp only [zPolyDivisorProdAux, Nat.mod_self, ↓reduceIte]
        have h1 : zPolyDivisorProdAux cyclotomicPhi (k + 1) k = prodP := by
          rw [hprod_eq, hm_eq]; rfl
        rw [h1, ← hm_eq]; exact hmul_eq
    refine ⟨hphi_monic, hdp, fun a ha1 ham d hda hdm => ?_⟩
    have hd_xa : qPolyDivides d (zPolyToQ (zPolyXnMinusOne a)) :=
      qPolyDivides_trans hda (qPolyDivides_of_zPolyDivides (by
        rw [← (ih a ham ha1).2.1]
        exact divisorProdAux_dvd_of_mem ha1 (Nat.le_refl a) (Nat.mod_self a)))
    have hd_xm : qPolyDivides d (zPolyToQ (zPolyXnMinusOne m)) :=
      qPolyDivides_trans hdm (qPolyDivides_of_zPolyDivides (by
        rw [← hdp]; exact divisorProdAux_dvd_of_mem hm (Nat.le_refl m) (Nat.mod_self m)))
    let g := Nat.gcd a m
    have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left m ha1
    have hgm : g ≤ m - 1 := by
      have : g ≤ a := Nat.gcd_le_left m ha1
      omega
    have hd_xg : qPolyDivides d (zPolyToQ (zPolyXnMinusOne g)) :=
      qPolyDivides_xnMinusOne_gcd (a + m) a m (Nat.le_refl _) ha1 hm d hd_xa hd_xm
    have hd_prod : qPolyDivides d (zPolyToQ prodP) := by
      rw [hprod_eq]
      exact qPolyDivides_trans hd_xg (qPolyDivides_of_zPolyDivides (by
        rw [← (ih g (by omega) hg1).2.1]
        exact divisorProdAux_dvd_sub hg1 (Nat.gcd_dvd_right a m) hgm))
    have hdd : qPolyDivides (qPolyMul d d) (zPolyToQ (zPolyXnMinusOne m)) := by
      obtain ⟨q1, hq1⟩ := hdm
      obtain ⟨q2, hq2⟩ := hd_prod
      refine ⟨qPolyMul q1 q2, ?_⟩
      have := qPoly_normalise_eq_of_eval_complex
        (p := zPolyToQ (zPolyXnMinusOne m))
        (q := qPolyMul (qPolyMul q1 q2) (qPolyMul d d)) fun z => by
          rw [← evalZPolyComplex_eq_evalQPolyComplex, ← hmul_eq, evalZPolyComplex_mul,
            evalZPolyComplex_eq_evalQPolyComplex, evalZPolyComplex_eq_evalQPolyComplex]
          have e1 := congrArg (fun p => evalQPolyComplex p z) hq1
          have e2 := congrArg (fun p => evalQPolyComplex p z) hq2
          simp only [evalQPolyComplex_normalise, qPoly_eval_mul] at e1 e2 ⊢
          rw [e1, e2]; grind
      simpa [qPolyMul, qPolyNormalise_idemp_pub] using this
    exact qPoly_xnMinusOne_squarefree hm hdd

public theorem cyclotomicPhi_family : IsCyclotomicFamily cyclotomicPhi := by
  refine ⟨by unfold cyclotomicPhi; rfl, fun n => ?_, fun n hn => (cyclotomicPhi_props n hn).2.1⟩
  cases n with
  | zero => unfold cyclotomicPhi; rfl
  | succ k => exact (cyclotomicPhi_props (k + 1) (by omega)).1.1

public theorem cyclotomicPhi_one : cyclotomicPhi 1 = [-1, 1] := by
  have h := (cyclotomicPhi_props 1 (by omega)).2.1
  unfold zPolyDivisorProd zPolyDivisorProdAux at h
  dsimp only [zPolyDivisorProdAux] at h
  simp only [Nat.mod_self, ↓reduceIte] at h
  rw [zPolyMul_one, ← (cyclotomicPhi_props 1 (by omega)).1.1] at h
  simpa [zPolyXnMinusOne] using h

private theorem alg_exists_euclid_divisor {n : Nat} (hn : 1 < n) :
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

/-- For a prime `p` (`1 < p`, `∀ a b, p ∣ a*b → p ∣ a ∨ p ∣ b`) not dividing `k` (`1 ≤ k`),
`Φ_{p*k}(x) * Φ_k(x) = Φ_k(x^p)`. -/
public theorem cyclotomicPhi_mul_prime_not_dvd {p k : Nat} (hp : 1 < p)
    (hpr : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b) (hk : 1 ≤ k) (hndvd : ¬ (p ∣ k)) :
    zPolyMul (cyclotomicPhi (p * k)) (cyclotomicPhi k) = zPolyInflate (cyclotomicPhi k) p := by
  induction k using Nat.strongRecOn with
  | ind m ih =>
    have hprod_inf : zPolyDivisorProd (fun d => zPolyInflate (cyclotomicPhi d) p) m =
        zPolyXnMinusOne (p * m) := by
      unfold zPolyDivisorProd
      rw [zPolyDivisorProdAux_eq_filter, ← zPolyFilterProd_inflate _ _ _ (by omega),
        ← zPolyDivisorProdAux_eq_filter]
      change zPolyInflate (zPolyDivisorProd cyclotomicPhi m) p = _
      rw [(cyclotomicPhi_props m hk).2.1, zPolyInflate_xnMinusOne hk (by omega), Nat.mul_comm]
    have hprod_pm : zPolyDivisorProd cyclotomicPhi (p * m) =
        zPolyMul (zPolyDivisorProd cyclotomicPhi m)
          (zPolyDivisorProd (fun d => cyclotomicPhi (p * d)) m) := by
      unfold zPolyDivisorProd
      rw [zPolyDivisorProdAux_eq_filter, zPolyDivisorProdAux_eq_filter,
        zPolyDivisorProdAux_eq_filter]
      rw [zPolyFilterProd_split cyclotomicPhi (fun d => decide (p * m % d = 0))
        (fun d => decide (m % d = 0)) (p * m)]
      congr 1
      · rw [zPolyFilterProd_extend_zero _ _ (Nat.le_mul_of_pos_left m (by omega))
          (fun d hd1 _ => by
            have : m % d ≠ 0 := by rw [Nat.mod_eq_of_lt hd1]; omega
            simp [this])]
        apply zPolyFilterProd_congr _ (fun _ _ _ _ => rfl)
        intro d hd1 hdm
        by_cases h1 : m % d = 0
        · have h2 : p * m % d = 0 :=
            Nat.mod_eq_zero_of_dvd
              (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_mul_left m p))
          simp [h1, h2]
        · simp [h1]
      · rw [zPolyFilterProd_mul_const_index cyclotomicPhi (fun d => decide (m % d = 0)) (by omega)]
        apply zPolyFilterProd_congr _ (fun _ _ _ _ => rfl)
        intro d hd1 hdpm
        by_cases hpd : d % p = 0
        · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hpd
          have hdiv : p * q / p = q := Nat.mul_div_right q (by omega)
          have hnd_m : m % (p * q) ≠ 0 := fun h0 =>
            hndvd (Nat.dvd_trans (Nat.dvd_mul_right p q) (Nat.dvd_of_mod_eq_zero h0))
          have hiff : p * m % (p * q) = 0 ↔ m % q = 0 := by
            constructor
            · intro h0
              obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
              have : m = q * t := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (by
                rw [← Nat.mul_assoc]; exact ht)
              exact Nat.mod_eq_zero_of_dvd ⟨t, this⟩
            · intro h0
              obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
              exact Nat.mod_eq_zero_of_dvd ⟨t, by rw [ht, Nat.mul_assoc]⟩
          by_cases hmq : m % q = 0
          · simp [hpd, hdiv, hmq, hnd_m, hiff.mpr hmq]
          · simp [hpd, hdiv, hmq, hnd_m, mt hiff.mp hmq]
        · have hne : ¬ (p * m % d = 0 ∧ m % d ≠ 0) := by
            rintro ⟨hpm0, hnm0⟩
            have hd_pm : d ∣ p * m := Nat.dvd_of_mod_eq_zero hpm0
            have hcop : Nat.gcd d p = 1 := by
              have hgd := Nat.gcd_dvd_right d p
              by_cases h1 : Nat.gcd d p = 1
              · exact h1
              · exfalso
                have hpos : 0 < Nat.gcd d p := Nat.gcd_pos_of_pos_right d (by omega)
                obtain ⟨r, hr1, hrd, _⟩ := alg_exists_euclid_divisor (n := Nat.gcd d p) (by omega)
                have hrp : r ∣ p := Nat.dvd_trans hrd hgd
                have hpr_self : p ∣ r := by
                  obtain ⟨s, hs⟩ := hrp
                  rcases hpr r s (by rw [← hs]; exact Nat.dvd_refl p) with h | h
                  · exact h
                  · have hsp : s ∣ p := by rw [hs]; exact Nat.dvd_mul_left _ _
                    have : s = p := Nat.dvd_antisymm hsp h
                    rw [this] at hs; have : r = 1 :=
                      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p)
                        (by simpa [Nat.one_mul] using hs.symm : r * p = 1 * p)
                    omega
                have hpeq : p = r := Nat.dvd_antisymm hpr_self hrp
                have hpd' : p ∣ d := hpeq ▸ Nat.dvd_trans hrd (Nat.gcd_dvd_left d p)
                exact hpd (Nat.mod_eq_zero_of_dvd hpd')
            have h1 := Nat.gcd_mul_right d m p
            rw [hcop, Nat.one_mul] at h1
            have hdm : d ∣ m := h1 ▸ Nat.dvd_gcd (Nat.dvd_mul_right d m) hd_pm
            exact hnm0 (Nat.mod_eq_zero_of_dvd hdm)
          simp only [hpd, decide_false, Bool.false_and]
          by_cases hpm0 : p * m % d = 0
          · by_cases hm0 : m % d = 0
            · simp [hpm0, hm0]
            · exact absurd ⟨hpm0, hm0⟩ hne
          · simp [hpm0]
    have hmul_eq : zPolyMul (zPolyMul (cyclotomicPhi (p * m)) (cyclotomicPhi m))
        (zPolyDivisorProdAux (fun d => zPolyInflate (cyclotomicPhi d) p) m (m - 1)) =
        zPolyMul (zPolyInflate (cyclotomicPhi m) p)
          (zPolyDivisorProdAux (fun d => zPolyInflate (cyclotomicPhi d) p) m (m - 1)) := by
      have hproper : zPolyMul (zPolyDivisorProdAux cyclotomicPhi m (m - 1))
          (zPolyDivisorProdAux (fun d => cyclotomicPhi (p * d)) m (m - 1)) =
          zPolyDivisorProdAux (fun d => zPolyInflate (cyclotomicPhi d) p) m (m - 1) := by
        suffices ∀ r, r ≤ m - 1 →
            zPolyMul (zPolyDivisorProdAux cyclotomicPhi m r)
              (zPolyDivisorProdAux (fun d => cyclotomicPhi (p * d)) m r) =
            zPolyDivisorProdAux (fun d => zPolyInflate (cyclotomicPhi d) p) m r from
          this (m - 1) (Nat.le_refl _)
        intro r; induction r with
        | zero => intro _; simp [zPolyDivisorProdAux, zPolyMul_one]; rfl
        | succ t iht =>
          intro htm
          simp only [zPolyDivisorProdAux]
          split
          · rename_i hdvd
            have htd : t + 1 ∣ m := Nat.dvd_of_mod_eq_zero hdvd
            have hnd : ¬ (p ∣ t + 1) := fun h => hndvd (Nat.dvd_trans h htd)
            have hstep := ih (t + 1) (by omega) (by omega) hnd
            rw [← hstep, ← iht (by omega), zPolyMul_assoc,
              ← zPolyMul_assoc (zPolyDivisorProdAux cyclotomicPhi m t),
              zPolyMul_comm (zPolyDivisorProdAux cyclotomicPhi m t),
              zPolyMul_assoc, ← zPolyMul_assoc, zPolyMul_comm (cyclotomicPhi (t + 1))]
          · exact iht (by omega)
      have hpm_eq := (cyclotomicPhi_props (p * m) (Nat.mul_pos (by omega) hk)).2.1
      rw [hprod_pm] at hpm_eq
      rw [← hprod_inf] at hpm_eq
      cases hm_eq : m with
      | zero => omega
      | succ k' =>
        unfold zPolyDivisorProd at hpm_eq
        simp only [hm_eq, zPolyDivisorProdAux, Nat.mod_self, ↓reduceIte] at hpm_eq
        have hproper' : zPolyMul (zPolyDivisorProdAux cyclotomicPhi (k' + 1) k')
            (zPolyDivisorProdAux (fun d => cyclotomicPhi (p * d)) (k' + 1) k') =
            zPolyDivisorProdAux (fun d => zPolyInflate (cyclotomicPhi d) p) (k' + 1) k' := by
          simpa [hm_eq] using hproper
        have hrearr' : zPolyMul (zPolyMul (cyclotomicPhi (p * (k' + 1))) (cyclotomicPhi (k' + 1)))
            (zPolyMul (zPolyDivisorProdAux cyclotomicPhi (k' + 1) k')
              (zPolyDivisorProdAux (fun d => cyclotomicPhi (p * d)) (k' + 1) k')) =
            zPolyMul (zPolyMul (cyclotomicPhi (k' + 1))
              (zPolyDivisorProdAux cyclotomicPhi (k' + 1) k'))
              (zPolyMul (cyclotomicPhi (p * (k' + 1)))
                (zPolyDivisorProdAux (fun d => cyclotomicPhi (p * d)) (k' + 1) k')) := by
          rw [zPolyMul_comm (cyclotomicPhi (p * (k' + 1))), zPolyMul_assoc,
            ← zPolyMul_assoc (cyclotomicPhi (p * (k' + 1))),
            zPolyMul_comm (cyclotomicPhi (p * (k' + 1))), zPolyMul_assoc, ← zPolyMul_assoc]
        simp only [Nat.add_sub_cancel]
        rw [← hproper', hrearr', hpm_eq, hproper']
    have hnz : zPolyNormalise (zPolyDivisorProdAux (fun d => zPolyInflate (cyclotomicPhi d) p)
        m (m - 1)) ≠ [] := by
      have hmon : zPolyIsMonic (zPolyDivisorProdAux (fun d => zPolyInflate (cyclotomicPhi d) p)
          m (m - 1)) := by
        apply divisorProdAux_monic; intro d hd1 hdm _
        have hm' := (cyclotomicPhi_props d hd1).1
        have hinf_m : zPolyIsMonic (zPolyInflate (cyclotomicPhi d) p) := by
          have hnorm : zPolyIsNormal (zPolyInflate (cyclotomicPhi d) p) := by
            cases p with | zero => omega | succ p' => cases p' with
              | zero => omega | succ _ => exact zPolyIsNormal_normalise _
          have hdpos : 1 ≤ (cyclotomicPhi d).length := by
            cases h' : cyclotomicPhi d with | nil => exact absurd h' hm'.2.1 | cons _ _ => simp
          let top := ((cyclotomicPhi d).length - 1) * p
          have htop : (zPolyInflate (cyclotomicPhi d) p).getD top 0 = 1 := by
            rw [zPolyInflate_getD _ (by omega), Nat.mul_mod_left]
            simp only [↓reduceIte]
            rw [Nat.mul_div_cancel _ (by omega), ← zPolyLead_eq_getD hm'.1 hm'.2.1, hm'.2.2]
          have hne : zPolyInflate (cyclotomicPhi d) p ≠ [] := fun h0 => by
            rw [h0] at htop; simp at htop
          have hge : top + 1 ≤ (zPolyInflate (cyclotomicPhi d) p).length :=
            Classical.byContradiction fun hlt => by
              rw [list_getD_eq_zero_of_le (by omega)] at htop
              exact absurd htop (by decide)
          have hle : (zPolyInflate (cyclotomicPhi d) p).length ≤ top + 1 :=
            Classical.byContradiction fun hgt => by
              have hl := zPolyIsNormal_last_ne_zero hnorm hne
              rw [zPolyInflate_getD _ (by omega)] at hl
              split at hl
              · rename_i hmod
                have hdiv_ge : (cyclotomicPhi d).length ≤
                    ((zPolyInflate (cyclotomicPhi d) p).length - 1) / p := by
                  have hdm := Nat.div_add_mod ((zPolyInflate (cyclotomicPhi d) p).length - 1) p
                  rw [hmod, Nat.add_zero] at hdm
                  have hqgt : (cyclotomicPhi d).length - 1 <
                      ((zPolyInflate (cyclotomicPhi d) p).length - 1) / p :=
                    Classical.byContradiction fun hqle => by
                      have : p * (((zPolyInflate (cyclotomicPhi d) p).length - 1) / p) ≤
                          p * ((cyclotomicPhi d).length - 1) :=
                        Nat.mul_le_mul_left p (by omega)
                      rw [hdm, Nat.mul_comm p] at this
                      omega
                  omega
                exact hl (list_getD_eq_zero_of_le hdiv_ge)
              · exact hl rfl
          have hlen_eq : (zPolyInflate (cyclotomicPhi d) p).length = top + 1 := by omega
          exact ⟨hnorm, hne, by rw [zPolyLead_eq_getD hnorm hne, hlen_eq]; simpa using htop⟩
        exact hinf_m
      rw [← hmon.1]; exact hmon.2.1
    have hcan := zPolyMul_cancel_right hnz hmul_eq
    have hnorm_r : zPolyIsNormal (zPolyInflate (cyclotomicPhi m) p) := by
      cases p with | zero => omega | succ p' => cases p' with
        | zero => omega | succ _ => exact zPolyIsNormal_normalise _
    unfold zPolyMul at hcan; rw [zPolyNormalise_idemp, ← hnorm_r] at hcan
    exact hcan

/-- For a prime `p` dividing `k` (`1 ≤ k`), `Φ_{p*k}(x) = Φ_k(x^p)`. -/
public theorem cyclotomicPhi_mul_prime_dvd {p k : Nat} (hp : 1 < p)
    (hpr : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b) (hk : 1 ≤ k) (hdvd : p ∣ k) :
    cyclotomicPhi (p * k) = zPolyInflate (cyclotomicPhi k) p := by
  induction k using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨m0, hm0⟩ := hdvd
    have hm0pos : 1 ≤ m0 := by cases m0 with | zero => simp at hm0; omega | succ _ => omega
    have hprod_inf : zPolyDivisorProd (fun d => zPolyInflate (cyclotomicPhi d) p) m =
        zPolyXnMinusOne (p * m) := by
      unfold zPolyDivisorProd
      rw [zPolyDivisorProdAux_eq_filter, ← zPolyFilterProd_inflate _ _ _ (by omega),
        ← zPolyDivisorProdAux_eq_filter]
      change zPolyInflate (zPolyDivisorProd cyclotomicPhi m) p = _
      rw [(cyclotomicPhi_props m hk).2.1, zPolyInflate_xnMinusOne hk (by omega), Nat.mul_comm]
    -- Split `∏_{d | m} Φ_d(x^p)` into `d | m0` (giving `x^{p*m0} - 1 = x^m - 1 = ∏_{d|m} Φ_d`)
    -- and `d ∤ m0` (where `p | d`, matching `d' = p*d` dividing `p*m` with `d' ∤ m`)!
    have hsplit_lhs : zPolyDivisorProd (fun d => zPolyInflate (cyclotomicPhi d) p) m =
        zPolyMul (zPolyXnMinusOne m)
          (zPolyFilterProd (fun d => zPolyInflate (cyclotomicPhi d) p)
            (fun d => decide (m % d = 0) && !decide (m0 % d = 0)) m) := by
      unfold zPolyDivisorProd
      rw [zPolyDivisorProdAux_eq_filter,
        zPolyFilterProd_split _ (fun d => decide (m % d = 0)) (fun d => decide (m0 % d = 0)) m]
      congr 1
      rw [zPolyFilterProd_extend_zero _ _ (by rw [hm0]; exact Nat.le_mul_of_pos_left m0 (by omega))
        (fun d hd1 _ => by
          have : m0 % d ≠ 0 := by rw [Nat.mod_eq_of_lt hd1]; omega
          simp [this])]
      have hcon : zPolyFilterProd (fun d => zPolyInflate (cyclotomicPhi d) p)
          (fun d => decide (m % d = 0) && decide (m0 % d = 0)) m0 =
          zPolyFilterProd (fun d => zPolyInflate (cyclotomicPhi d) p)
            (fun d => decide (m0 % d = 0)) m0 := by
        apply zPolyFilterProd_congr _ (fun _ _ _ _ => rfl)
        intro d _ _
        by_cases h0 : m0 % d = 0
        · have hm' : m % d = 0 := Nat.mod_eq_zero_of_dvd
            (by rw [hm0]; exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_left m0 p))
          simp [h0, hm']
        · simp [h0]
      rw [hcon, ← zPolyFilterProd_inflate _ _ _ (by omega), ← zPolyDivisorProdAux_eq_filter]
      change zPolyInflate (zPolyDivisorProd cyclotomicPhi m0) p = _
      rw [(cyclotomicPhi_props m0 hm0pos).2.1, zPolyInflate_xnMinusOne hm0pos (by omega),
        Nat.mul_comm, ← hm0]
    have hsplit_rhs : zPolyDivisorProd cyclotomicPhi (p * m) =
        zPolyMul (zPolyXnMinusOne m)
          (zPolyFilterProd (fun d => cyclotomicPhi (p * d))
            (fun d => decide (m % d = 0) && !decide (m0 % d = 0)) m) := by
      unfold zPolyDivisorProd
      rw [zPolyDivisorProdAux_eq_filter,
        zPolyFilterProd_split cyclotomicPhi (fun d => decide (p * m % d = 0))
          (fun d => decide (m % d = 0)) (p * m)]
      congr 1
      · rw [zPolyFilterProd_extend_zero _ _ (Nat.le_mul_of_pos_left m (by omega))
          (fun d hd1 _ => by
            have : m % d ≠ 0 := by rw [Nat.mod_eq_of_lt hd1]; omega
            simp [this])]
        have hcon : zPolyFilterProd cyclotomicPhi
            (fun d => decide (p * m % d = 0) && decide (m % d = 0)) m =
            zPolyFilterProd cyclotomicPhi (fun d => decide (m % d = 0)) m := by
          apply zPolyFilterProd_congr _ (fun _ _ _ _ => rfl)
          intro d _ _
          by_cases h0 : m % d = 0
          · have hpm' : p * m % d = 0 :=
              Nat.mod_eq_zero_of_dvd
                (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_left m p))
            simp [h0, hpm']
          · simp [h0]
        rw [hcon, ← zPolyDivisorProdAux_eq_filter]
        exact (cyclotomicPhi_props m hk).2.1
      · rw [zPolyFilterProd_mul_const_index cyclotomicPhi
          (fun d => decide (m % d = 0) && !decide (m0 % d = 0)) (by omega)]
        apply zPolyFilterProd_congr _ (fun _ _ _ _ => rfl)
        intro d hd1 _
        by_cases hpd : d % p = 0
        · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hpd
          have hdiv : p * q / p = q := Nat.mul_div_right q (by omega)
          have hiff1 : p * m % (p * q) = 0 ↔ m % q = 0 := by
            constructor
            · intro h0; obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
              exact Nat.mod_eq_zero_of_dvd ⟨t, Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
                (by rw [← Nat.mul_assoc]; exact ht)⟩
            · intro h0; obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
              exact Nat.mod_eq_zero_of_dvd ⟨t, by rw [ht, Nat.mul_assoc]⟩
          have hiff2 : m % (p * q) = 0 ↔ m0 % q = 0 := by
            rw [hm0]; constructor
            · intro h0; obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
              exact Nat.mod_eq_zero_of_dvd ⟨t, Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
                (by rw [← Nat.mul_assoc]; exact ht)⟩
            · intro h0; obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
              exact Nat.mod_eq_zero_of_dvd ⟨t, by rw [ht, Nat.mul_assoc]⟩
          by_cases hmq : m % q = 0 <;> by_cases hm0q : m0 % q = 0 <;>
            simp [hpd, hdiv, hmq, hm0q, hiff1, hiff2]
        · have hne : ¬ (p * m % d = 0 ∧ m % d ≠ 0) := by
            rintro ⟨hpm0, hnm0⟩
            have hd_pm : d ∣ p * m := Nat.dvd_of_mod_eq_zero hpm0
            have hcop : Nat.gcd d p = 1 := by
              by_cases h1 : Nat.gcd d p = 1
              · exact h1
              · exfalso
                have hpos : 0 < Nat.gcd d p := Nat.gcd_pos_of_pos_right d (by omega)
                obtain ⟨r, hr1, hrd, _⟩ := alg_exists_euclid_divisor (n := Nat.gcd d p) (by omega)
                have hrp : r ∣ p := Nat.dvd_trans hrd (Nat.gcd_dvd_right d p)
                have hpr_self : p ∣ r := by
                  obtain ⟨s, hs⟩ := hrp
                  rcases hpr r s (by rw [← hs]; exact Nat.dvd_refl p) with h | h
                  · exact h
                  · have hsp : s ∣ p := by rw [hs]; exact Nat.dvd_mul_left _ _
                    have : s = p := Nat.dvd_antisymm hsp h
                    rw [this] at hs
                    have : r = 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p)
                      (by simpa using hs.symm)
                    omega
                have hpeq : p = r := Nat.dvd_antisymm hpr_self hrp
                exact hpd (Nat.mod_eq_zero_of_dvd (hpeq ▸ Nat.dvd_trans hrd (Nat.gcd_dvd_left d p)))
            have h1 := Nat.gcd_mul_right d m p
            rw [hcop, Nat.one_mul] at h1
            exact hnm0 (Nat.mod_eq_zero_of_dvd (h1 ▸ Nat.dvd_gcd (Nat.dvd_mul_right d m) hd_pm))
          simp only [hpd, decide_false, Bool.false_and]
          by_cases hpm0 : p * m % d = 0
          · by_cases hm0' : m % d = 0
            · simp [hpm0, hm0']
            · exact absurd ⟨hpm0, hm0'⟩ hne
          · simp [hpm0]
    have hEq := ((cyclotomicPhi_props (p * m) (Nat.mul_pos (by omega) hk)).2.1).trans hprod_inf.symm
    rw [hsplit_rhs, hsplit_lhs] at hEq
    have hxm_ne : zPolyNormalise (zPolyXnMinusOne m) ≠ [] := by
      rw [← (zPolyIsMonic_xnMinusOne hk).1]; exact (zPolyIsMonic_xnMinusOne hk).2.1
    rw [zPolyMul_comm (zPolyXnMinusOne m), zPolyMul_comm (zPolyXnMinusOne m)] at hEq
    have hfilt_eq := zPolyMul_cancel_right hxm_ne hEq
    cases hm_c : m with
    | zero => omega
    | succ k' =>
      have hm0lt : m0 < k' + 1 := by
        have : p * m0 = k' + 1 := by rw [← hm0, hm_c]
        have : 2 * m0 ≤ p * m0 := Nat.mul_le_mul_right m0 (by omega)
        omega
      have hm0_not : m0 % (k' + 1) ≠ 0 := by
        rw [Nat.mod_eq_of_lt hm0lt]; omega
      simp only [hm_c, zPolyFilterProd, Nat.mod_self, decide_true, hm0_not, decide_false,
        Bool.not_false, Bool.and_true, ↓reduceIte] at hfilt_eq
      -- On proper divisors `d ≤ k'` with `d | m` and `d ∤ m0`, we have `p | d`, so IH applies!
      have hproper_eq : zPolyFilterProd (fun d => cyclotomicPhi (p * d))
          (fun d => decide ((k' + 1) % d = 0) && !decide (m0 % d = 0)) k' =
          zPolyFilterProd (fun d => zPolyInflate (cyclotomicPhi d) p)
            (fun d => decide ((k' + 1) % d = 0) && !decide (m0 % d = 0)) k' := by
        apply zPolyFilterProd_congr (fun _ _ _ => rfl)
        intro d hd1 hdk hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hcond
        have hd_m : d ∣ p * m0 := by rw [← hm0, hm_c]; exact Nat.dvd_of_mod_eq_zero hcond.1
        have hpd : p ∣ d := Classical.byContradiction fun hnp => by
          have hcop : Nat.gcd d p = 1 := by
            by_cases h1 : Nat.gcd d p = 1
            · exact h1
            · exfalso
              have hpos : 0 < Nat.gcd d p := Nat.gcd_pos_of_pos_right d (by omega)
              obtain ⟨r, hr1, hrd, _⟩ := alg_exists_euclid_divisor (n := Nat.gcd d p) (by omega)
              have hrp : r ∣ p := Nat.dvd_trans hrd (Nat.gcd_dvd_right d p)
              have hpr_self : p ∣ r := by
                obtain ⟨s, hs⟩ := hrp
                rcases hpr r s (by rw [← hs]; exact Nat.dvd_refl p) with h | h
                · exact h
                · have hsp : s ∣ p := by rw [hs]; exact Nat.dvd_mul_left _ _
                  have : s = p := Nat.dvd_antisymm hsp h
                  rw [this] at hs
                  have : r = 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p)
                    (by simpa using hs.symm)
                  omega
              exact hnp (Nat.dvd_antisymm hpr_self hrp ▸ Nat.dvd_trans hrd (Nat.gcd_dvd_left d p))
          have h1 := Nat.gcd_mul_right d m0 p
          rw [hcop, Nat.one_mul] at h1
          exact hcond.2 (Nat.mod_eq_zero_of_dvd (h1 ▸ Nat.dvd_gcd (Nat.dvd_mul_right d m0) hd_m))
        rw [ih d (by omega) hd1 hpd]
      rw [hproper_eq] at hfilt_eq
      unfold zPolyMul at hfilt_eq; rw [zPolyNormalise_idemp, zPolyNormalise_idemp] at hfilt_eq
      change zPolyMul (cyclotomicPhi (p * (k' + 1))) _ =
        zPolyMul (zPolyInflate (cyclotomicPhi (k' + 1)) p) _ at hfilt_eq
      have hrest_ne : zPolyNormalise (zPolyFilterProd (fun d => zPolyInflate (cyclotomicPhi d) p)
          (fun d => decide ((k' + 1) % d = 0) && !decide (m0 % d = 0)) k') ≠ [] := by
        -- product of monic polynomials is monic hence nonzero
        suffices ∀ r, zPolyIsMonic (zPolyFilterProd (fun d => zPolyInflate (cyclotomicPhi d) p)
            (fun d => decide ((k' + 1) % d = 0) && !decide (m0 % d = 0)) r) by
          rw [← (this k').1]; exact (this k').2.1
        intro r; induction r with
        | zero => exact ⟨rfl, by simp [zPolyFilterProd, zPolyOne], rfl⟩
        | succ t iht =>
          simp only [zPolyFilterProd]
          split
          · apply zPolyIsMonic_mul _ iht
            have hm' := (cyclotomicPhi_props (t + 1) (by omega)).1
            have hnorm : zPolyIsNormal (zPolyInflate (cyclotomicPhi (t + 1)) p) := by
              cases p with | zero => omega | succ p' => cases p' with
                | zero => omega | succ _ => exact zPolyIsNormal_normalise _
            have hdpos : 1 ≤ (cyclotomicPhi (t + 1)).length := by
              cases h' : cyclotomicPhi (t + 1) with
              | nil => exact absurd h' hm'.2.1
              | cons _ _ => simp
            let top := ((cyclotomicPhi (t + 1)).length - 1) * p
            have htop : (zPolyInflate (cyclotomicPhi (t + 1)) p).getD top 0 = 1 := by
              rw [zPolyInflate_getD _ (by omega), Nat.mul_mod_left]
              simp only [↓reduceIte]
              rw [Nat.mul_div_cancel _ (by omega : 0 < p),
                ← zPolyLead_eq_getD hm'.1 hm'.2.1, hm'.2.2]
            have hne : zPolyInflate (cyclotomicPhi (t + 1)) p ≠ [] := fun h0 => by
              rw [h0] at htop; simp at htop
            have hge : top + 1 ≤ (zPolyInflate (cyclotomicPhi (t + 1)) p).length :=
              Classical.byContradiction fun hlt => by
                rw [list_getD_eq_zero_of_le (by omega)] at htop
                exact absurd htop (by decide)
            have hle : (zPolyInflate (cyclotomicPhi (t + 1)) p).length ≤ top + 1 :=
              Classical.byContradiction fun hgt => by
                have hl := zPolyIsNormal_last_ne_zero hnorm hne
                rw [zPolyInflate_getD _ (by omega)] at hl
                split at hl
                · rename_i hmod
                  have hdiv_ge : (cyclotomicPhi (t + 1)).length ≤
                      ((zPolyInflate (cyclotomicPhi (t + 1)) p).length - 1) / p := by
                    have hdm :=
                      Nat.div_add_mod ((zPolyInflate (cyclotomicPhi (t + 1)) p).length - 1) p
                    rw [hmod, Nat.add_zero] at hdm
                    have hqgt : (cyclotomicPhi (t + 1)).length - 1 <
                        ((zPolyInflate (cyclotomicPhi (t + 1)) p).length - 1) / p :=
                      Classical.byContradiction fun hqle => by
                        have : p * (((zPolyInflate (cyclotomicPhi (t + 1)) p).length - 1) / p) ≤
                            p * ((cyclotomicPhi (t + 1)).length - 1) :=
                          Nat.mul_le_mul_left p (by omega)
                        rw [hdm, Nat.mul_comm p] at this
                        omega
                    omega
                  exact hl (list_getD_eq_zero_of_le hdiv_ge)
                · exact hl rfl
            exact ⟨hnorm, hne, by
              rw [zPolyLead_eq_getD hnorm hne,
                show (zPolyInflate (cyclotomicPhi (t + 1)) p).length =
                top + 1 by omega]; simpa using htop⟩
          · exact iht
      have hcan := zPolyMul_cancel_right hrest_ne hfilt_eq
      have hnorm_l : zPolyIsNormal (cyclotomicPhi (p * (k' + 1))) :=
        (cyclotomicPhi_props (p * (k' + 1)) (Nat.mul_pos (by omega) (by omega))).1.1
      have hnorm_r : zPolyIsNormal (zPolyInflate (cyclotomicPhi (k' + 1)) p) := by
        cases p with | zero => omega | succ p' => cases p' with
          | zero => omega | succ _ => exact zPolyIsNormal_normalise _
      rw [← hnorm_l, ← hnorm_r] at hcan; exact hcan

public theorem zPolyInflate_comp (p : FmpzPoly) {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    zPolyInflate (zPolyInflate p a) b = zPolyInflate p (a * b) := by
  have h1 := zPolyNormalise_eq_of_eval_complex (a := zPolyInflate (zPolyInflate p a) b)
    (b := zPolyInflate p (a * b)) fun z => by
      rw [evalZPolyComplex_inflate _ hb, evalZPolyComplex_inflate _ ha,
        evalZPolyComplex_inflate _ (Nat.mul_pos ha hb)]
      have hpow : (z ^ b) ^ a = z ^ (a * b) := by
        have hadd : ∀ u v : Nat, z ^ (u + v) = z ^ u * z ^ v := by
          intro u v; induction u with
          | zero => rw [Nat.zero_add]; change z ^ v = 1 * z ^ v; grind
          | succ s ihs =>
            rw [Nat.succ_add]; change z * z ^ (s + v) = (z * z ^ s) * z ^ v; rw [ihs]; grind
        have hgo : ∀ k : Nat, (z ^ b) ^ k = z ^ (k * b) := by
          intro k; induction k with
          | zero => simp; rfl
          | succ t iht =>
            rw [show (t + 1) * b = b + t * b by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm],
              hadd]
            change z ^ b * (z ^ b) ^ t = _; rw [iht]
        exact hgo a
      rw [hpow]
  have hn1 : zPolyIsNormal (zPolyInflate (zPolyInflate p a) b) := by
    cases b with | zero => omega | succ b' => cases b' with
      | zero => exact zPolyIsNormal_normalise _ | succ _ => exact zPolyIsNormal_normalise _
  have hn2 : zPolyIsNormal (zPolyInflate p (a * b)) := by
    cases h : a * b with | zero => have := Nat.mul_pos ha hb; omega | succ c' => cases c' with
      | zero => exact zPolyIsNormal_normalise _ | succ _ => exact zPolyIsNormal_normalise _
  rw [← hn1, ← hn2] at h1; exact h1

/-- For `1 ≤ rad`, `1 ≤ mult`, if every prime divisor of `mult` divides `rad`, then
`Φ_{rad * mult}(x) = Φ_{rad}(x^{mult})`. -/
public theorem cyclotomicPhi_mul_rad {rad mult : Nat} (hrad : 1 ≤ rad) (hmult : 1 ≤ mult)
    (hsupp : ∀ p : Nat, 1 < p → (∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b) → p ∣ mult → p ∣ rad) :
    cyclotomicPhi (rad * mult) = zPolyInflate (cyclotomicPhi rad) mult := by
  induction mult using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; rw [Nat.mul_one]
      unfold zPolyInflate; exact (cyclotomicPhi_props rad hrad).1.1
    · obtain ⟨p, hp1, hpm, hpr⟩ := alg_exists_euclid_divisor (n := m) (by omega)
      obtain ⟨m', rfl⟩ := hpm
      have hm'pos : 1 ≤ m' := by cases m' with | zero => simp at hmult | succ _ => omega
      have hprad : p ∣ rad := hsupp p hp1 hpr (Nat.dvd_mul_right p m')
      have hpm'_rad : p ∣ rad * m' := Nat.dvd_trans hprad (Nat.dvd_mul_right rad m')
      have hlt : m' < p * m' := by
        have h1 : 1 * m' < p * m' := Nat.mul_lt_mul_of_pos_right hp1 hm'pos
        omega
      have heq : rad * (p * m') = p * (rad * m') := by
        rw [← Nat.mul_assoc, Nat.mul_comm rad p, Nat.mul_assoc]
      rw [heq, cyclotomicPhi_mul_prime_dvd hp1 hpr (Nat.mul_pos hrad hm'pos) hpm'_rad,
        ih m' hlt hm'pos (fun q hq1 hqpr hqm' =>
          hsupp q hq1 hqpr (Nat.dvd_trans hqm' (Nat.dvd_mul_left m' p))),
        zPolyInflate_comp _ hm'pos (by omega), Nat.mul_comm m' p]

public theorem cyclotomicPhi_length_le {n : Nat} (hn : 1 ≤ n) :
    (cyclotomicPhi n).length ≤ n + 1 := by
  have hdvd : zPolyDivides (cyclotomicPhi n) (zPolyXnMinusOne n) := by
    rw [← (cyclotomicPhi_props n hn).2.1]
    exact divisorProdAux_dvd_of_mem hn (Nat.le_refl n) (Nat.mod_self n)
  obtain ⟨q, hq⟩ := hdvd
  rw [← (zPolyIsMonic_xnMinusOne hn).1] at hq
  have hphi := (cyclotomicPhi_props n hn).1
  have hqne : zPolyNormalise q ≠ [] := fun h0 => by
    rw [← zPolyMul_normalise_left, h0, zPolyZero_mul] at hq
    exact (zPolyIsMonic_xnMinusOne hn).2.1 hq
  rw [← zPolyMul_normalise_left] at hq
  have hml := zPolyMul_lead_length (zPolyIsNormal_normalise q) hphi.1 hqne hphi.2.1
  rw [← hq] at hml
  have hxn_len : (zPolyXnMinusOne n).length = n + 1 := by
    cases n with | zero => omega | succ k => simp [zPolyXnMinusOne]
  have hqpos : 1 ≤ (zPolyNormalise q).length := by
    cases h' : zPolyNormalise q with | nil => exact absurd h' hqne | cons _ _ => simp
  omega

/-! ## `#assert_std3` Verification Guards -/

#assert_std3 qPolyXgcdRef_spec
#assert_std3 zPolyIsGcd_of_modular_witness
#assert_std3 zPolyMonicDiv_spec
#assert_std3 cyclotomicPhi_props
#assert_std3 cyclotomicPhi_family
#assert_std3 cyclotomicPhi_mul_prime_not_dvd
#assert_std3 cyclotomicPhi_mul_prime_dvd
#assert_std3 cyclotomicPhi_mul_rad
#assert_std3 cyclotomicPhi_length_le

end

end LeanQbe.T.Examples.Flint.Proofs
