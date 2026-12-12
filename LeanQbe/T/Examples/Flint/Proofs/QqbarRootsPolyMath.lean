/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.MatrixCharpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Algebraic Polynomial & Cauchy-Bound Math for FLINT `qqbar_roots`
(`Proofs/QqbarRootsPolyMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) algebraic foundation for `Flint/Src/QqbarRoots.lean`:
1. `cRealAbs`, `evalZPolyC`/`evalQPolyC`/`zPolySgnRat` bridges, midpoint geometry.
2. Complex polynomial degree bound (`evalZPolyC_root_count_le_deg`,
   `evalZPolyC_roots_complete_of_deg`).
3. Squarefree simple-root theorem (`zPoly_sqfree_simple_roots`, `zPoly_gcd_const_simple_roots`,
   `zPolyPrimitivePart_simple_roots`, `zPoly_sqfree_length_ge_two`).
4. Power-of-two Cauchy real-root bound (`qqbar_cauchy_bound_pow2_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

public section

/-! ## 1. `cRealAbs`, Evaluation Bridges, Sign Predicates, & Midpoint Geometry -/

theorem cRealAbs_nonneg (x : CReal) : (0 : CReal) ≤ cRealAbs x := by
  unfold cRealAbs; split
  · assumption
  · rename_i h; have := CReal.le_total 0 x; grind

theorem cRealAbs_eq_of_nonneg {x : CReal} (h : (0 : CReal) ≤ x) : cRealAbs x = x := by
  unfold cRealAbs; simp only [h, ↓reduceIte]

theorem cRealAbs_eq_of_nonpos {x : CReal} (h : x ≤ (0 : CReal)) : cRealAbs x = -x := by
  unfold cRealAbs; split
  · rename_i h0; have : x = 0 := CReal.le_antisymm h h0; subst this; grind
  · rfl

theorem arb_abs_contains_cRealAbs {vres : ArbVal} {r : CReal}
    (h : (0 ≤ r → vres.contains r) ∧ (r ≤ 0 → vres.contains (-r))) :
    vres.contains (cRealAbs r) := by
  rcases CReal.le_total 0 r with h0 | h0
  · rw [cRealAbs_eq_of_nonneg h0]; exact h.1 h0
  · rw [cRealAbs_eq_of_nonpos h0]; exact h.2 h0

private theorem rat_inv_ne_zero {q : Rat} (hq : q ≠ 0) : q⁻¹ ≠ 0 := fun h0 => by
  have h1 := Rat.mul_inv_cancel q hq; rw [h0, Rat.mul_zero] at h1; exact absurd h1 (by decide)

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h0 => by
  have h1 : a * b * b⁻¹ = 0 := by rw [h0, Rat.zero_mul]
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one] at h1; exact ha h1

theorem evalZPolyC_ofRat (P : FmpzPoly) (x : Rat) :
    evalZPolyC P (CReal.ofRat x, 0) = (CReal.ofRat (evalZPoly P x), 0) := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    unfold evalZPolyC evalZPoly; rw [ih]
    apply Prod.ext
    · change CReal.ofRat (c : Rat) + (CReal.ofRat x * CReal.ofRat (evalZPoly cs x) - 0 * 0) =
        CReal.ofRat ((c : Rat) + x * evalZPoly cs x)
      rw [CReal.ofRat_add, CReal.ofRat_mul]; grind
    · change 0 + (CReal.ofRat x * 0 + 0 * CReal.ofRat (evalZPoly cs x)) = 0; grind

theorem evalZPolyC_real_im_zero (P : FmpzPoly) (r : CReal) :
    (evalZPolyC P (r, 0)).2 = 0 := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    unfold evalZPolyC
    change 0 + (r * (evalZPolyC cs (r, 0)).2 + 0 * (evalZPolyC cs (r, 0)).1) = 0
    rw [ih]; grind

theorem evalQPolyC_ofZPoly_iff {cs : FmpzPoly} {den : Nat} (hd : 0 < den) (z : CComplex) :
    evalQPolyC (qPolyOfZPoly cs den) z = (0, 0) ↔ evalZPolyC cs z = (0, 0) := by
  rw [evalQPolyC_eq_evalQPolyComplex, evalZPolyC_eq_evalZPolyComplex,
    evalQPolyComplex_ofZPoly cs den z]
  have hden : ((den : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  have hinv : CComplex.ofRat ((1 : Rat) / ((den : Int) : Rat)) ≠ (0, 0) := fun h0 => by
    have h1 := CReal.ofRat_inj.mp (congrArg Prod.fst h0)
    have h2 : (1 : Rat) / ((den : Int) : Rat) ≠ 0 := by
      rw [rat_intCast_natCast, Rat.div_def, Rat.one_mul]; exact rat_inv_ne_zero hden
    exact h2 h1
  constructor
  · intro h
    rcases CComplex.cMul_eq_zero_iff.mp h with h1 | h2
    · exact absurd h1 hinv
    · exact h2
  · intro h; rw [h]; change _ * (0 : CComplex) = 0; grind

theorem evalQPolyC_ofZPoly_one (P : FmpzPoly) (z : CComplex) :
    evalQPolyC (qPolyOfZPoly P 1) z = evalZPolyC P z := by
  rw [evalQPolyC_eq_evalQPolyComplex, evalZPolyC_eq_evalZPolyComplex,
    evalQPolyComplex_ofZPoly P 1 z]
  have h1 : (1 : Rat) / (((1 : Nat) : Int) : Rat) = 1 := by
    rw [Rat.div_def]; simp; grind
  rw [h1]; change (1 : CComplex) * evalZPolyComplex P z = evalZPolyComplex P z; grind

theorem evalQPolyC_sub (a b : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolySub a b) z = evalQPolyC a z - evalQPolyC b z := by
  rw [evalQPolyC_eq_evalQPolyComplex, evalQPolyC_eq_evalQPolyComplex,
    evalQPolyC_eq_evalQPolyComplex]
  exact evalQPolyComplex_sub a b z

theorem evalQPolyC_mul (a b : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyMul a b) z = evalQPolyC a z * evalQPolyC b z := by
  rw [evalQPolyC_eq_evalQPolyComplex, evalQPolyC_eq_evalQPolyComplex,
    evalQPolyC_eq_evalQPolyComplex]
  exact evalQPolyComplex_mul a b z

theorem evalQPolyC_scale (c : Rat) (p : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyScale c p) z = CComplex.ofRat c * evalQPolyC p z := by
  rw [evalQPolyC_eq_evalQPolyComplex, evalQPolyC_eq_evalQPolyComplex]
  exact evalQPolyComplex_scale c p z

theorem zPolySgnRat_neg_iff (P : FmpzPoly) (x : Rat) :
    zPolySgnRat P x = -1 ↔ evalZPoly P x < 0 := by
  unfold zPolySgnRat; dsimp only; split
  · exact ⟨fun _ => ‹_›, fun _ => rfl⟩
  · split <;> constructor <;> intro h <;> grind

theorem zPolySgnRat_zero_iff (P : FmpzPoly) (x : Rat) :
    zPolySgnRat P x = 0 ↔ evalZPoly P x = 0 := by
  unfold zPolySgnRat; dsimp only; split
  · constructor <;> intro h <;> grind
  · split <;> constructor <;> intro h <;> grind

theorem zPolySgnRat_pos_iff (P : FmpzPoly) (x : Rat) :
    zPolySgnRat P x = 1 ↔ 0 < evalZPoly P x := by
  unfold zPolySgnRat; dsimp only; split
  · constructor <;> intro h <;> grind
  · split
    · exact ⟨fun _ => ‹_›, fun _ => rfl⟩
    · constructor <;> intro h <;> grind

theorem zPolySgnRat_mul_neg_of_opp {P : FmpzPoly} {lo hi : Rat}
    (hlo : zPolySgnRat P lo = -1 ∨ zPolySgnRat P lo = 1)
    (hhi : zPolySgnRat P hi = -1 ∨ zPolySgnRat P hi = 1)
    (hne : zPolySgnRat P lo ≠ zPolySgnRat P hi) :
    evalZPoly P lo * evalZPoly P hi < 0 := by
  rcases hlo with h1 | h1 <;> rcases hhi with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · have a := (zPolySgnRat_neg_iff P lo).mp h1
    have b := (zPolySgnRat_pos_iff P hi).mp h2
    have hpos := Rat.mul_pos (show 0 < -evalZPoly P lo by grind) b; grind
  · have a := (zPolySgnRat_pos_iff P lo).mp h1
    have b := (zPolySgnRat_neg_iff P hi).mp h2
    have hpos := Rat.mul_pos a (show 0 < -evalZPoly P hi by grind); grind
  · exact absurd (h1.trans h2.symm) hne

theorem rat_mid_strict_between {a b : Rat} (h : a < b) :
    a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  grind

theorem rat_mid_bisect_zero_inv (lo hi : Rat) :
    ((lo + (lo + hi) / 2) / 2 + ((lo + hi) / 2 + hi) / 2) / 2 = (lo + hi) / 2 := by
  grind

theorem zPolyPrimitivePart_length_eq {P : FmpzPoly} (hn : zPolyIsNormal P) (hne : P ≠ []) :
    (zPolyPrimitivePart P).length = P.length := by
  have hsc := zPolyScale_content_primitivePart P; dsimp only at hsc
  let c : Int := if zPolyLead P < 0 then -(zPolyContent P : Int) else (zPolyContent P : Int)
  have hneN : zPolyNormalise P ≠ [] := by rw [← hn]; exact hne
  have hcpos : 0 < zPolyContent P := zPolyContent_pos hneN
  have hcnz : c ≠ 0 := by dsimp only [c]; split <;> omega
  have hpr := zPolyPrimitivePart_props hneN
  have hneP : zPolyPrimitivePart P ≠ [] := hpr.1.2.1
  have hnormP : zPolyIsNormal (zPolyPrimitivePart P) := hpr.1.1
  have hposP : 0 < (zPolyPrimitivePart P).length := List.length_pos_iff.mpr hneP
  have hlenSc : (zPolyScale c (zPolyPrimitivePart P)).length = (zPolyPrimitivePart P).length := by
    unfold zPolyScale
    have hlast := zPolyIsNormal_last_ne_zero hnormP hneP
    have hmapLen : ((zPolyPrimitivePart P).map (fun x => c * x)).length =
        (zPolyPrimitivePart P).length := List.length_map ..
    have hlastMap : ((zPolyPrimitivePart P).map (fun x => c * x)).getD
        (((zPolyPrimitivePart P).map (fun x => c * x)).length - 1) 0 ≠ 0 := by
      rw [hmapLen, list_getD_lt (by rw [hmapLen]; omega), List.getElem_map]
      have hget := list_getD_lt (i := (zPolyPrimitivePart P).length - 1) (d := (0 : Int))
        (l := zPolyPrimitivePart P) (by omega)
      rw [← hget]; exact Int.mul_ne_zero hcnz hlast
    have hnormMap := zPolyIsNormal_of_last_ne_zero (Or.inr hlastMap)
    rw [← hnormMap, hmapLen]
  have heq : (zPolyScale c (zPolyPrimitivePart P)).length = P.length := by
    change (zPolyScale c (zPolyPrimitivePart P)).length = P.length
    rw [hsc, ← hn]
  omega

/-! ## 2. Complex Polynomial Degree Bound (`evalZPolyC_root_count_le_deg`) -/

private def cRuffiniR : List CComplex → CComplex → List CComplex
  | [], _ => []
  | [_], _ => []
  | _ :: d :: ds, r => evalComplexPoly (d :: ds) r :: cRuffiniR (d :: ds) r

private theorem cRuffiniR_length (p : List CComplex) (r : CComplex) :
    (cRuffiniR p r).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons _ cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds => simp only [cRuffiniR, List.length_cons, ih]; omega

private theorem cRuffiniR_eval (p : List CComplex) (r z : CComplex) :
    evalComplexPoly p z =
      (z - r) * evalComplexPoly (cRuffiniR p r) z + evalComplexPoly p r := by
  induction p with
  | nil => change (0 : CComplex) = (z - r) * 0 + 0; grind
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [cRuffiniR, evalComplexPoly]
      change c + z * 0 = (z - r) * 0 + (c + r * 0); grind
    | cons d ds =>
      simp only [cRuffiniR, evalComplexPoly]
      change c + z * evalComplexPoly (d :: ds) z =
        (z - r) * (evalComplexPoly (d :: ds) r + z * evalComplexPoly (cRuffiniR (d :: ds) r) z) +
          (c + r * evalComplexPoly (d :: ds) r)
      rw [ih]; grind

private theorem cRuffiniR_last (p : List CComplex) (r : CComplex) (hp : 2 ≤ p.length) :
    (cRuffiniR p r).getD ((cRuffiniR p r).length - 1) 0 = p.getD (p.length - 1) 0 := by
  match p with
  | [] => simp at hp
  | [_] => simp at hp
  | [_, b] =>
    simp only [cRuffiniR, List.length_cons, List.length_nil, evalComplexPoly]
    change b + r * 0 = b; grind
  | _ :: b :: c :: ds =>
    have ih := cRuffiniR_last (b :: c :: ds) r (by simp)
    simp only [cRuffiniR, List.length_cons] at ih ⊢
    have hlen : (cRuffiniR (b :: c :: ds) r).length = (c :: ds).length := by
      rw [cRuffiniR_length]; simp
    have hpos : 0 < (cRuffiniR (b :: c :: ds) r).length := by rw [hlen]; simp
    have h1 : (evalComplexPoly (b :: c :: ds) r :: cRuffiniR (b :: c :: ds) r).getD
        (cRuffiniR (b :: c :: ds) r).length 0 =
        (cRuffiniR (b :: c :: ds) r).getD ((cRuffiniR (b :: c :: ds) r).length - 1) 0 := by
      rw [show (cRuffiniR (b :: c :: ds) r).length =
        ((cRuffiniR (b :: c :: ds) r).length - 1) + 1 by omega]
      rfl
    simpa [h1] using ih

private theorem cPoly_root_count_le :
    ∀ (n : Nat) (p : List CComplex) (zs : List CComplex),
      p.length = n + 1 → p.getD n 0 ≠ 0 →
      zs.Nodup → (∀ z ∈ zs, evalComplexPoly p z = 0) →
      zs.length ≤ n
  | 0, p, zs, hlen, hlast, _, hroots => by
    cases p with
    | nil => simp at hlen
    | cons a as =>
      cases as with
      | cons _ _ => simp at hlen
      | nil =>
        cases zs with
        | nil => exact Nat.le_refl 0
        | cons z _ =>
          have hz := hroots z (List.mem_cons_self ..)
          simp only [evalComplexPoly] at hz
          have ha : a = 0 := by change a + z * 0 = 0 at hz; grind
          exact absurd ha hlast
  | n + 1, p, zs, hlen, hlast, hnodup, hroots => by
    cases zs with
    | nil => exact Nat.zero_le _
    | cons r rest =>
      have hnd : r ∉ rest ∧ rest.Nodup := List.nodup_cons.mp hnodup
      have hr0 : evalComplexPoly p r = 0 := hroots r (List.mem_cons_self ..)
      let q := cRuffiniR p r
      have hqLen : q.length = n + 1 := by dsimp [q]; rw [cRuffiniR_length, hlen]; omega
      have hqLast : q.getD n 0 ≠ 0 := by
        have h := cRuffiniR_last p r (by omega)
        change q.getD (q.length - 1) 0 = p.getD (p.length - 1) 0 at h
        rw [hqLen, hlen] at h
        have h' : q.getD n 0 = p.getD (n + 1) 0 := by simpa using h
        rw [h']; exact hlast
      have hqRoots : ∀ z ∈ rest, evalComplexPoly q z = 0 := by
        intro z hz
        have hpz : evalComplexPoly p z = 0 := hroots z (List.mem_cons_of_mem r hz)
        have hrf := cRuffiniR_eval p r z
        rw [hpz, hr0] at hrf
        have hmul : (z - r) * evalComplexPoly q z = 0 := by
          change (0 : CComplex) = (z - r) * evalComplexPoly q z + 0 at hrf; grind
        rcases CComplex.cMul_eq_zero_iff.mp hmul with hzr | hqz
        · have heq : z = r := by
            have h1 : z.1 - r.1 = 0 := congrArg Prod.fst hzr
            have h2 : z.2 - r.2 = 0 := congrArg Prod.snd hzr
            exact Prod.ext (by grind) (by grind)
          exact absurd (heq ▸ hz) hnd.1
        · exact hqz
      have ih := cPoly_root_count_le n q rest hqLen hqLast hnd.2 hqRoots
      simp only [List.length_cons]; omega

/-- **Degree Bound on Complex Roots:** a nonzero normalized `FmpzPoly` `P` has at most
`P.length - 1` distinct roots in `ℂ`. -/
theorem evalZPolyC_root_count_le_deg {P : FmpzPoly} (hn : zPolyIsNormal P) (hne : P ≠ [])
    {zs : List CComplex} (hnd : zs.Nodup) (hroots : ∀ z ∈ zs, evalZPolyC P z = (0, 0)) :
    zs.length ≤ P.length - 1 := by
  let pC := P.map fun c : Int => CComplex.ofRat (c : Rat)
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hlen : pC.length = (P.length - 1) + 1 := by simp [pC]; omega
  have hlastZ : P.getD (P.length - 1) 0 ≠ 0 := zPolyIsNormal_last_ne_zero hn hne
  have hlastC : pC.getD (P.length - 1) 0 ≠ 0 := by
    rw [list_getD_lt (by simp [pC]; omega)]
    simp only [pC, List.getElem_map]
    intro h0
    have h1 := congrArg Prod.fst h0
    have h2 : (P[P.length - 1]'(by omega) : Rat) = 0 := CReal.ofRat_inj.mp h1
    have h3 : P[P.length - 1]'(by omega) = 0 :=
      Rat.intCast_inj.mp (h2.trans (show (0 : Rat) = ((0 : Int) : Rat) from rfl))
    rw [list_getD_lt (by omega)] at hlastZ
    exact hlastZ h3
  exact cPoly_root_count_le (P.length - 1) pC zs hlen hlastC hnd fun z hz => by
    have := hroots z hz; rwa [evalZPolyC_eq_evalZPolyComplex] at this

/-- **Root-Set Completeness at Full Degree:** `deg P` pairwise-distinct roots of `P` exhaust ALL
complex roots of `P`. -/
theorem evalZPolyC_roots_complete_of_deg {P : FmpzPoly} (hn : zPolyIsNormal P) (hne : P ≠ [])
    {zs : List CComplex} (hnd : zs.Nodup) (hlen : zs.length = P.length - 1)
    (hroots : ∀ z ∈ zs, evalZPolyC P z = (0, 0)) :
    ∀ w : CComplex, evalZPolyC P w = (0, 0) → w ∈ zs := by
  intro w hw
  apply Classical.byContradiction; intro hnot
  have hnd' : (w :: zs).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hr' : ∀ z ∈ w :: zs, evalZPolyC P z = (0, 0) := by
    intro z hz; rcases List.mem_cons.mp hz with rfl | hmem
    · exact hw
    · exact hroots z hmem
  have hle := evalZPolyC_root_count_le_deg hn hne hnd' hr'
  simp only [List.length_cons, hlen] at hle; omega

/-! ## 3. Squarefree Simple-Root Theorem (`zPoly_sqfree_simple_roots`) -/

private theorem zPolyDeriv_isNormal (P : FmpzPoly) : zPolyIsNormal (zPolyDeriv P) := by
  cases P with
  | nil => rfl
  | cons _ _ => exact zPolyIsNormal_normalise _

private theorem qPolyDeriv_isNormal (p : FmpqPoly) : qPolyIsNormal (qPolyDeriv p) := by
  cases p with
  | nil => exact qPolyIsNormal_nil
  | cons _ _ => exact qPolyIsNormal_normalise _

private theorem zPolyToQ_isNormal {P : FmpzPoly} (hn : zPolyIsNormal P) :
    qPolyIsNormal (zPolyToQ P) := by
  have h := qPolyDivMap_normal hn (by decide : (1 : Int) ≠ 0)
  have heq : (P.map fun c : Int => (c : Rat) / ((1 : Int) : Rat)) = zPolyToQ P := by
    unfold zPolyToQ; apply List.map_congr_left; intro c _
    rw [Rat.div_def]; change (c : Rat) * (1 : Rat)⁻¹ = (c : Rat); grind
  rwa [heq] at h

private theorem qPolyDeriv_zPolyToQ (P : FmpzPoly) :
    qPolyDeriv (zPolyToQ P) = zPolyToQ (zPolyDeriv P) := by
  apply qPoly_eq_of_normal_getD (qPolyDeriv_isNormal _) (zPolyToQ_isNormal (zPolyDeriv_isNormal P))
  intro i
  rw [qPolyDeriv_getD]
  have h1 : (zPolyToQ P).getD (i + 1) 0 = (P.getD (i + 1) 0 : Rat) := by
    unfold zPolyToQ
    by_cases hi : i + 1 < P.length
    · rw [list_getD_lt (by simp [hi]), List.getElem_map, list_getD_lt hi]
    · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]; rfl
  have h2 : (zPolyToQ (zPolyDeriv P)).getD i 0 = ((zPolyDeriv P).getD i 0 : Rat) := by
    unfold zPolyToQ
    by_cases hi : i < (zPolyDeriv P).length
    · rw [list_getD_lt (by simp [hi]), List.getElem_map, list_getD_lt hi]
    · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]; rfl
  rw [h1, h2, zPolyDeriv_getD, Rat.intCast_mul, rat_intCast_natCast]

private theorem qPolyDeriv_ne_nil {p : FmpqPoly} (hn : qPolyIsNormal p) (hlen : 2 ≤ p.length) :
    qPolyDeriv p ≠ [] ∧ (qPolyDeriv p).length < p.length := by
  have hne : p ≠ [] := fun h0 => by rw [h0] at hlen; simp at hlen
  have hlast : p.getD (p.length - 1) 0 ≠ 0 := qPolyIsNormal_last_ne_zero hn hne
  have hdg : (qPolyDeriv p).getD (p.length - 2) 0 ≠ 0 := by
    rw [qPolyDeriv_getD, show p.length - 2 + 1 = p.length - 1 by omega]
    exact rat_mul_ne_zero (rat_natCast_ne_zero (by omega)) hlast
  have hneD : qPolyDeriv p ≠ [] := fun h0 => by rw [h0] at hdg; simp at hdg
  refine ⟨hneD, ?_⟩
  cases p with
  | nil => simp at hlen
  | cons _ cs =>
    unfold qPolyDeriv
    have hle := qPolyNormalise_length_le (qPolyDerivAux 1 cs)
    have haux : ∀ (idx : Nat) (l : FmpqPoly), (qPolyDerivAux idx l).length = l.length := by
      intro idx l; induction l generalizing idx with
      | nil => rfl | cons _ _ ih => simp [qPolyDerivAux, ih]
    rw [haux] at hle; simp only [List.length_cons]; omega

private def qPolyMonomial (c : Rat) (deg : Nat) : FmpqPoly :=
  if c = 0 then [] else List.replicate deg 0 ++ [c]

private theorem qPolyMonomial_getD (c : Rat) (deg k : Nat) :
    (qPolyMonomial c deg).getD k 0 = if k = deg then c else 0 := by
  unfold qPolyMonomial; split
  · rename_i hc; subst hc; simp
  · by_cases hk : k < deg
    · rw [list_getD_lt (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
      have hne : k ≠ deg := by omega
      simp [hne]
    · by_cases heq : k = deg
      · subst heq; simp only [↓reduceIte]
        rw [list_getD_lt (by simp), List.getElem_append_right (by simp)]; simp
      · simp only [heq, ↓reduceIte]
        rw [list_getD_eq_zero_of_le (by simp; omega)]

private theorem qPolyAddRaw_getD (u v : FmpqPoly) (m : Nat) :
    (qPolyAddRaw u v).getD m 0 = u.getD m 0 + v.getD m 0 := by
  induction u generalizing v m with
  | nil => simp [qPolyAddRaw]; grind
  | cons a as ih =>
    cases v with
    | nil => simp [qPolyAddRaw]; grind
    | cons b bs =>
      cases m with
      | zero => simp [qPolyAddRaw]
      | succ r =>
        simp only [qPolyAddRaw, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        exact ih bs r

private theorem qPolySub_getD (x y : FmpqPoly) (i : Nat) :
    (qPolySub x y).getD i 0 = x.getD i 0 - y.getD i 0 := by
  unfold qPolySub qPolyAdd qPolyNeg
  rw [qPolyNormalise_getD, qPolyAddRaw_getD, qPolyNormalise_getD]
  have hneg : (y.map fun c => -c).getD i 0 = -(y.getD i 0) := by
    by_cases hi : i < y.length
    · rw [list_getD_lt (by simp [hi]), List.getElem_map, list_getD_lt hi]
    · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]; rfl
  rw [hneg]; grind

private theorem polyRatSum_single' (m : Nat) (f : Nat → Rat) (idx : Nat)
    (h0 : ∀ i, i < m → i ≠ idx → f i = 0) :
    polyRatSum f m = if idx < m then f idx else 0 := by
  induction m with
  | zero => simp [polyRatSum]
  | succ t ih =>
    simp only [polyRatSum, ih fun i hi hne => h0 i (by omega) hne]
    by_cases hti : idx = t
    · subst hti; simp; grind
    · have hft : f t = 0 := h0 t (by omega) (Ne.symm hti)
      rw [hft, Rat.add_zero]
      by_cases hlt : idx < t
      · simp [hlt, show idx < t + 1 by omega]
      · simp [hlt, show ¬ idx < t + 1 by omega]

private theorem qPoly_exists_divrem (a b : FmpqPoly) (hb : qPolyIsNormal b) (hbNe : b ≠ []) :
    ∃ q r : FmpqPoly, qPolyIsNormal q ∧ qPolyIsNormal r ∧
      (r = [] ∨ r.length < b.length) ∧
      qPolyNormalise a = qPolyAdd (qPolyMul q b) r := by
  suffices h : ∀ (n : Nat) (a : FmpqPoly), a.length ≤ n → qPolyIsNormal a →
      ∃ q r : FmpqPoly, qPolyIsNormal q ∧ qPolyIsNormal r ∧
        (r = [] ∨ r.length < b.length) ∧ a = qPolyAdd (qPolyMul q b) r by
    exact h (qPolyNormalise a).length (qPolyNormalise a) (Nat.le_refl _) (qPolyIsNormal_normalise a)
  intro n; induction n with
  | zero =>
    intro a hlen _
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha; exact ⟨[], [], rfl, rfl, Or.inl rfl, rfl⟩
  | succ k ih =>
    intro a hlen ha
    by_cases hlt : a.length < b.length
    · refine ⟨[], a, rfl, ha, Or.inr hlt, ?_⟩
      apply qPoly_eq_of_normal_getD ha (qPolyIsNormal_add _ _)
      intro i; unfold qPolyAdd qPolyMul qPolyMulRaw; rw [qPolyNormalise_getD]
      simp [qPolyNormalise, qPolyAddRaw]
    · have hbPos : 0 < b.length := List.length_pos_iff.mpr hbNe
      have hbl : b.getD (b.length - 1) 0 ≠ 0 := qPolyIsNormal_last_ne_zero hb hbNe
      let shift := a.length - b.length
      let factor := a.getD (a.length - 1) 0 / b.getD (b.length - 1) 0
      let term := qPolyMonomial factor shift
      let a' := qPolySub a (qPolyMul term b)
      have ha'Norm : qPolyIsNormal a' := qPolyIsNormal_sub _ _
      have ha'Len : a'.length ≤ k := by
        have hzero : ∀ j, a.length - 1 ≤ j → a'.getD j 0 = 0 := by
          intro j hj
          rw [qPolySub_getD, qPolyMul_getD]
          rw [polyRatSum_single' (j + 1) _ shift (fun i _ hne => by
            dsimp [term]; rw [qPolyMonomial_getD]; simp [hne])]
          have hsj : shift ≤ j := by dsimp [shift]; omega
          simp only [show shift < j + 1 by omega, ↓reduceIte]
          dsimp [term]; rw [qPolyMonomial_getD]; simp only [↓reduceIte]
          by_cases hjeq : j = a.length - 1
          · subst hjeq
            have hjs : a.length - 1 - shift = b.length - 1 := by dsimp [shift]; omega
            rw [hjs]; dsimp [factor]; rw [Rat.div_mul_cancel hbl]; grind
          · rw [list_getD_eq_zero_of_le (by omega),
              list_getD_eq_zero_of_le (by dsimp [shift]; omega)]; grind
        by_cases ha'e : a' = []
        · rw [ha'e]; simp
        · have hneL := qPolyIsNormal_last_ne_zero ha'Norm ha'e
          have hpos := List.length_pos_iff.mpr ha'e
          have hltA : a'.length - 1 < a.length - 1 := by
            apply Classical.byContradiction; intro hge
            exact hneL (hzero (a'.length - 1) (by omega))
          omega
      obtain ⟨q', r, _, hr, hrl, heq'⟩ := ih a' ha'Len ha'Norm
      refine ⟨qPolyAdd term q', r, qPolyIsNormal_add _ _, hr, hrl, ?_⟩
      apply qPoly_eq_of_normal_evalC ha (qPolyIsNormal_add _ _)
      intro z
      have h1 := congrArg (fun p => evalQPolyComplex p z) heq'
      dsimp only [a'] at h1
      rw [evalQPolyComplex_sub, evalQPolyComplex_mul, evalQPolyComplex_add,
        evalQPolyComplex_mul] at h1
      rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_add]; grind

private theorem qPoly_exists_bezout (a b : FmpqPoly) (ha : qPolyIsNormal a) (hb : qPolyIsNormal b) :
    ∃ g s t : FmpqPoly, qPolyIsNormal g ∧
      qPolyDivides g a ∧ qPolyDivides g b ∧
      g = qPolyAdd (qPolyMul s a) (qPolyMul t b) := by
  suffices h : ∀ (n : Nat) (a b : FmpqPoly), b.length ≤ n → qPolyIsNormal a → qPolyIsNormal b →
      ∃ g s t : FmpqPoly, qPolyIsNormal g ∧
        qPolyDivides g a ∧ qPolyDivides g b ∧
        g = qPolyAdd (qPolyMul s a) (qPolyMul t b) from h b.length a b (Nat.le_refl _) ha hb
  intro n; induction n with
  | zero =>
    intro a b hlen ha _
    have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hb0
    refine ⟨a, qPolyOne, [], ha, qPolyDivides_self a, qPolyDivides_zero a, ?_⟩
    apply qPoly_eq_of_normal_evalC ha (qPolyIsNormal_add _ _)
    intro z; rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
      evalQPolyComplex_one, evalQPolyComplex_nil]; grind
  | succ k ih =>
    intro a b hlen ha hb
    by_cases hb0 : b = []
    · subst hb0
      refine ⟨a, qPolyOne, [], ha, qPolyDivides_self a, qPolyDivides_zero a, ?_⟩
      apply qPoly_eq_of_normal_evalC ha (qPolyIsNormal_add _ _)
      intro z; rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
        evalQPolyComplex_one, evalQPolyComplex_nil]; grind
    · obtain ⟨q, r, _, hr, hrl, heq⟩ := qPoly_exists_divrem a b hb hb0
      have hrLen : r.length ≤ k := by
        rcases hrl with rfl | hlt
        · exact Nat.zero_le k
        · omega
      obtain ⟨g, s, t, hg, hgb, hgr, hbez⟩ := ih b r hrLen hb hr
      have hga : qPolyDivides g a := by
        obtain ⟨u1, hu1⟩ := hgb; obtain ⟨u2, hu2⟩ := hgr
        refine ⟨qPolyAdd (qPolyMul q u1) u2, ?_⟩
        rw [heq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) (qPolyIsNormal_mul _ _)
        intro z
        have hbE := congrArg (fun p => evalQPolyComplex p z) hu1
        have hrE := congrArg (fun p => evalQPolyComplex p z) hu2
        rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at hbE hrE
        rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
          evalQPolyComplex_add, evalQPolyComplex_mul, hbE, hrE]; grind
      refine ⟨g, t, qPolySub s (qPolyMul t q), hg, hga, hgb, ?_⟩
      apply qPoly_eq_of_normal_evalC hg (qPolyIsNormal_add _ _)
      intro z
      have h1 := congrArg (fun p => evalQPolyComplex p z) hbez
      have h2 := congrArg (fun p => evalQPolyComplex p z) heq
      rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul] at h1
      rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_mul] at h2
      rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
        evalQPolyComplex_sub, evalQPolyComplex_mul, h1]; grind

private theorem qPolyDivides_mul_right' {d a : FmpqPoly} (b : FmpqPoly) (h : qPolyDivides d a) :
    qPolyDivides d (qPolyMul a b) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨qPolyMul b q, ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z
  have h1 := congrArg (fun p => evalQPolyComplex p z) hq
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at h1
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul,
    evalQPolyComplex_mul, h1]; grind

private theorem qPolyDivides_add' {d a b : FmpqPoly}
    (h1 : qPolyDivides d a) (h2 : qPolyDivides d b) : qPolyDivides d (qPolyAdd a b) := by
  obtain ⟨q1, hq1⟩ := h1; obtain ⟨q2, hq2⟩ := h2
  refine ⟨qPolyAdd q1 q2, ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z
  have ha := congrArg (fun p => evalQPolyComplex p z) hq1
  have hb := congrArg (fun p => evalQPolyComplex p z) hq2
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at ha hb
  rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_mul,
    evalQPolyComplex_add, ha, hb]; grind

private theorem qPolyDivides_trans' {a b c : FmpqPoly}
    (h1 : qPolyDivides a b) (h2 : qPolyDivides b c) : qPolyDivides a c := by
  obtain ⟨q1, hq1⟩ := h1; obtain ⟨q2, hq2⟩ := h2
  refine ⟨qPolyMul q2 q1, ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z
  have h1e := congrArg (fun p => evalQPolyComplex p z) hq1
  have h2e := congrArg (fun p => evalQPolyComplex p z) hq2
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at h1e h2e
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul, h2e, h1e]; grind

private theorem qPolyDivides_coprime_mul {a b c : FmpqPoly}
    (hcop : ∃ s t : FmpqPoly, qPolyOne = qPolyAdd (qPolyMul s a) (qPolyMul t b))
    (hdiv : qPolyDivides a (qPolyMul b c)) : qPolyDivides a c := by
  obtain ⟨s, t, hst⟩ := hcop; obtain ⟨q, hq⟩ := hdiv
  refine ⟨qPolyAdd (qPolyMul s c) (qPolyMul t q), ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z
  have h1 := congrArg (fun p => evalQPolyComplex p z) hst
  have h2 := congrArg (fun p => evalQPolyComplex p z) hq
  rw [evalQPolyComplex_one, evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul] at h1
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul] at h2
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_add,
    evalQPolyComplex_mul, evalQPolyComplex_mul]
  have : evalQPolyComplex c z = 1 * evalQPolyComplex c z := by grind
  rw [this, h1]; grind

private theorem qPolyDivides_coprime_both {a b c : FmpqPoly}
    (hcop : ∃ s t : FmpqPoly, qPolyOne = qPolyAdd (qPolyMul s a) (qPolyMul t b))
    (ha : qPolyDivides a c) (hb : qPolyDivides b c) : qPolyDivides (qPolyMul a b) c := by
  obtain ⟨qa, hqa⟩ := ha; obtain ⟨qb, hqb⟩ := hb
  have hbc : qPolyDivides b (qPolyMul a qa) := by
    refine ⟨qb, ?_⟩
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
    intro z
    have e1 := congrArg (fun p => evalQPolyComplex p z) hqa
    have e2 := congrArg (fun p => evalQPolyComplex p z) hqb
    rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at e1 e2
    rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul]
    grind
  have hcop' : ∃ s t : FmpqPoly, qPolyOne = qPolyAdd (qPolyMul s b) (qPolyMul t a) := by
    obtain ⟨s, t, hst⟩ := hcop
    refine ⟨t, s, ?_⟩
    apply qPoly_eq_of_normal_evalC qPolyIsNormal_one (qPolyIsNormal_add _ _)
    intro z
    have h1 := congrArg (fun p => evalQPolyComplex p z) hst
    rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul] at h1 ⊢; rw [h1]; grind
  obtain ⟨u, hu⟩ := qPolyDivides_coprime_mul hcop' hbc
  refine ⟨u, ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z
  have h1 := congrArg (fun p => evalQPolyComplex p z) hqa
  have h2 := congrArg (fun p => evalQPolyComplex p z) hu
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at h1 h2
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul, h1, h2]; grind

private def qPolyPow (p : FmpqPoly) : Nat → FmpqPoly
  | 0 => qPolyOne
  | n + 1 => qPolyMul p (qPolyPow p n)

private theorem qPolyPow_isNormal (p : FmpqPoly) (n : Nat) : qPolyIsNormal (qPolyPow p n) := by
  cases n with | zero => exact qPolyIsNormal_one | succ _ => exact qPolyIsNormal_mul _ _

private theorem qPolyPow_ne_nil {p : FmpqPoly} (hp : qPolyIsNormal p) (hne : p ≠ []) (n : Nat) :
    qPolyPow p n ≠ [] := by
  induction n with
  | zero => simp [qPolyPow, qPolyOne]
  | succ k ih =>
    have hlen := qPolyMul_length_eq hp (qPolyPow_isNormal p k) hne ih
    intro h0; change qPolyMul p (qPolyPow p k) = [] at h0; rw [h0] at hlen; simp at hlen
    have := List.length_pos_iff.mpr hne; have := List.length_pos_iff.mpr ih; omega

private theorem qPolyPow_length {p : FmpqPoly} (hp : qPolyIsNormal p) (hne : p ≠ []) (n : Nat) :
    (qPolyPow p n).length = n * (p.length - 1) + 1 := by
  induction n with
  | zero => simp [qPolyPow, qPolyOne]
  | succ k ih =>
    have hlen := qPolyMul_length_eq hp (qPolyPow_isNormal p k) hne (qPolyPow_ne_nil hp hne k)
    change (qPolyMul p (qPolyPow p k)).length = _
    rw [hlen, ih]
    have h1 := List.length_pos_iff.mpr hne
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem qPolyPow_coprime {a b : FmpqPoly} (n : Nat)
    (hcop : ∃ s t : FmpqPoly, qPolyOne = qPolyAdd (qPolyMul s a) (qPolyMul t b)) :
    ∃ s t : FmpqPoly, qPolyOne = qPolyAdd (qPolyMul s (qPolyPow a n)) (qPolyMul t b) := by
  induction n with
  | zero =>
    refine ⟨qPolyOne, [], ?_⟩
    apply qPoly_eq_of_normal_evalC qPolyIsNormal_one (qPolyIsNormal_add _ _)
    intro z; rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
      evalQPolyComplex_one, evalQPolyComplex_nil]
    simp only [qPolyPow, evalQPolyComplex_one, cAdd_eq, cMul_eq]; grind
  | succ k ih =>
    obtain ⟨s1, t1, h1⟩ := hcop; obtain ⟨s2, t2, h2⟩ := ih
    refine ⟨qPolyMul s1 s2, qPolyAdd (qPolyMul (qPolyMul s1 a) t2) t1, ?_⟩
    apply qPoly_eq_of_normal_evalC qPolyIsNormal_one (qPolyIsNormal_add _ _)
    intro z
    have e1 := congrArg (fun p => evalQPolyComplex p z) h1
    have e2 := congrArg (fun p => evalQPolyComplex p z) h2
    rw [evalQPolyComplex_one, evalQPolyComplex_add, evalQPolyComplex_mul,
      evalQPolyComplex_mul] at e1 e2
    simp only [qPolyPow, evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_one]; grind

private theorem qPolyPow_deriv_divides (f : FmpqPoly) (k : Nat) (hk : 1 ≤ k) :
    qPolyDivides (qPolyPow f (k - 1)) (qPolyDeriv (qPolyPow f k)) := by
  cases k with
  | zero => omega
  | succ m =>
    clear hk
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => simp only [qPolyPow]; exact qPolyDivides_one _
    | succ j ih =>
      change qPolyDivides (qPolyPow f (j + 1)) (qPolyDeriv (qPolyMul f (qPolyPow f (j + 1))))
      rw [qPolyDeriv_mul]
      apply qPolyDivides_add'
      · exact ⟨qPolyDeriv f, (qPolyIsNormal_mul _ _).symm⟩
      · obtain ⟨q, hq⟩ := ih
        refine ⟨q, ?_⟩
        apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
        intro z
        have h1 := congrArg (fun p => evalQPolyComplex p z) hq
        rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at h1
        rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul, h1]
        simp only [qPolyPow, evalQPolyComplex_mul, cMul_eq]; grind

private theorem qPoly_exists_irred_factor (D : FmpqPoly) (hD : qPolyIsNormal D)
    (hD2 : 2 ≤ D.length) :
    ∃ F : FmpqPoly, qPolyIsNormal F ∧ 2 ≤ F.length ∧ qPolyDivides F D ∧
      ∀ A : FmpqPoly, qPolyIsNormal A → qPolyDivides A F → A.length ≤ 1 ∨ A.length = F.length := by
  suffices h : ∀ (n : Nat) (D : FmpqPoly), D.length ≤ n → qPolyIsNormal D → 2 ≤ D.length →
      ∃ F : FmpqPoly, qPolyIsNormal F ∧ 2 ≤ F.length ∧ qPolyDivides F D ∧
        ∀ A : FmpqPoly, qPolyIsNormal A → qPolyDivides A F → A.length ≤ 1 ∨ A.length = F.length from
    h D.length D (Nat.le_refl _) hD hD2
  intro n; induction n with
  | zero => intro _ h1 _ h2; omega
  | succ k ih =>
    intro D hlen hD hD2
    by_cases hirr : ∀ A : FmpqPoly, qPolyIsNormal A → qPolyDivides A D →
        A.length ≤ 1 ∨ A.length = D.length
    · exact ⟨D, hD, hD2, qPolyDivides_self D, hirr⟩
    · have hex : ∃ A : FmpqPoly, qPolyIsNormal A ∧ qPolyDivides A D ∧
          2 ≤ A.length ∧ A.length < D.length := by
        apply Classical.byContradiction; intro hno; apply hirr; intro A hA hAD
        have hle := qPolyDivides_length_le hA hD (fun h0 => by rw [h0] at hD2; simp at hD2) hAD
        by_cases h1 : A.length ≤ 1
        · exact Or.inl h1
        · by_cases h2 : A.length = D.length
          · exact Or.inr h2
          · exact False.elim (hno ⟨A, hA, hAD, by omega, by omega⟩)
      obtain ⟨A, hA, hAD, hA2, hAlt⟩ := hex
      obtain ⟨F, hF, hF2, hFA, hFir⟩ := ih A (by omega) hA hA2
      exact ⟨F, hF, hF2, qPolyDivides_trans' hFA hAD, hFir⟩

private theorem qPoly_irred_coprime_of_not_dvd {F A : FmpqPoly}
    (hF : qPolyIsNormal F) (hF2 : 2 ≤ F.length)
    (hFir : ∀ B : FmpqPoly, qPolyIsNormal B → qPolyDivides B F → B.length ≤ 1 ∨ B.length = F.length)
    (hA : qPolyIsNormal A) (hndvd : ¬ qPolyDivides F A) :
    ∃ s t : FmpqPoly, qPolyOne = qPolyAdd (qPolyMul s F) (qPolyMul t A) := by
  obtain ⟨g, s, t, hg, hgF, hgA, hbez⟩ := qPoly_exists_bezout F A hF hA
  have hFne : F ≠ [] := fun h0 => by rw [h0] at hF2; simp at hF2
  have hgNe : g ≠ [] := fun h0 => by
    obtain ⟨q, hq⟩ := hgF; rw [h0] at hq
    have : qPolyNormalise F = [] := by
      rw [hq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
      intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_nil]; grind
    rw [← hF] at this; exact hFne this
  rcases hFir g hg hgF with hlen1 | hlenF
  · have hg1 : g.length = 1 := by have := List.length_pos_iff.mpr hgNe; omega
    have hc : g.getD 0 0 ≠ 0 := by
      have := qPolyIsNormal_last_ne_zero hg hgNe; simpa [hg1] using this
    let inv := (1 : Rat) / g.getD 0 0
    refine ⟨qPolyScale inv s, qPolyScale inv t, ?_⟩
    apply qPoly_eq_of_normal_evalC qPolyIsNormal_one (qPolyIsNormal_add _ _)
    intro z
    have hge : evalQPolyComplex g z = CComplex.ofRat (g.getD 0 0) := by
      cases g with
      | nil => simp at hg1
      | cons c cs =>
        cases cs with | cons _ _ => simp at hg1 | nil => exact evalQPolyComplex_singleton c z
    have h1 := congrArg (fun p => evalQPolyComplex p z) hbez
    rw [hge, evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul] at h1
    rw [evalQPolyComplex_one, evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
      evalQPolyComplex_scale, evalQPolyComplex_scale]
    have hinv : CComplex.ofRat inv * CComplex.ofRat (g.getD 0 0) = 1 := by
      dsimp [inv]; rw [← CComplex.ofRat_mul_grind, Rat.div_def, Rat.one_mul,
        Rat.inv_mul_cancel _ hc]; rfl
    simp only [cAdd_eq, cMul_eq] at h1 ⊢
    have hmul : CComplex.ofRat inv * (evalQPolyComplex s z * evalQPolyComplex F z +
        evalQPolyComplex t z * evalQPolyComplex A z) = 1 := by rw [← h1, hinv]
    grind
  · obtain ⟨q, hq⟩ := hgF
    let qn := qPolyNormalise q
    have hqnNorm : qPolyIsNormal qn := qPolyIsNormal_normalise q
    have hqMul : qPolyNormalise F = qPolyMul qn g := by
      rw [hq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
      intro z; simp [qn, evalQPolyComplex_mul, evalQPolyComplex_normalise]
    have hqnNe : qn ≠ [] := fun h0 => by
      rw [h0] at hqMul
      have : qPolyNormalise F = [] := by
        rw [hqMul]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
        intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_nil]; grind
      rw [← hF] at this; exact hFne this
    have hlenM := qPolyMul_length_eq hqnNorm hg hqnNe hgNe
    rw [← hqMul, ← hF, hlenF] at hlenM
    have hqn1 : qn.length = 1 := by have := List.length_pos_iff.mpr hqnNe; omega
    have hFg : qPolyDivides F g := by
      have hc : qn.getD 0 0 ≠ 0 := by
        have := qPolyIsNormal_last_ne_zero hqnNorm hqnNe; simpa [hqn1] using this
      refine ⟨[(1 : Rat) / qn.getD 0 0], ?_⟩
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
      intro z
      have h1 := congrArg (fun p => evalQPolyComplex p z) hqMul
      rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at h1
      have hqe : evalQPolyComplex qn z = CComplex.ofRat (qn.getD 0 0) := by
        cases hqnc : qn with
        | nil => rw [hqnc] at hqn1; simp at hqn1
        | cons c cs =>
          cases cs with
          | cons _ _ => rw [hqnc] at hqn1; simp at hqn1
          | nil => exact evalQPolyComplex_singleton c z
      rw [hqe] at h1
      rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_singleton, h1]
      have hinv : CComplex.ofRat ((1 : Rat) / qn.getD 0 0) * CComplex.ofRat (qn.getD 0 0) = 1 := by
        rw [← CComplex.ofRat_mul_grind, Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ hc]; rfl
      simp only [cMul_eq] at h1 ⊢; grind
    exact absurd (qPolyDivides_trans' hFg hgA) hndvd

private theorem qPoly_factor_pow (F A : FmpqPoly) (hF : qPolyIsNormal F) (hF2 : 2 ≤ F.length)
    (hA : qPolyIsNormal A) (hAne : A ≠ []) :
    ∃ (k : Nat) (A0 : FmpqPoly), qPolyIsNormal A0 ∧ A0 ≠ [] ∧
      ¬ qPolyDivides F A0 ∧ A = qPolyMul (qPolyPow F k) A0 := by
  suffices h : ∀ (n : Nat) (A : FmpqPoly), A.length ≤ n → qPolyIsNormal A → A ≠ [] →
      ∃ (k : Nat) (A0 : FmpqPoly), qPolyIsNormal A0 ∧ A0 ≠ [] ∧
        ¬ qPolyDivides F A0 ∧ A = qPolyMul (qPolyPow F k) A0 from
    h A.length A (Nat.le_refl _) hA hAne
  intro n; induction n with
  | zero => intro A hlen _ hne; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | succ m ih =>
    intro A hlen hA hAne
    by_cases hdvd : qPolyDivides F A
    · obtain ⟨q, hq⟩ := hdvd
      let qn := qPolyNormalise q
      have hqn : qPolyIsNormal qn := qPolyIsNormal_normalise q
      have hAeq : A = qPolyMul qn F := by
        rw [hA, hq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
        intro z; simp [qn, evalQPolyComplex_mul, evalQPolyComplex_normalise]
      have hqnNe : qn ≠ [] := fun h0 => by
        rw [h0] at hAeq; exact hAne (hAeq.trans (by simp [qPolyMul, qPolyMulRaw, qPolyNormalise]))
      have hFne : F ≠ [] := fun h0 => by rw [h0] at hF2; simp at hF2
      have hlenM := qPolyMul_length_eq hqn hF hqnNe hFne
      rw [← hAeq] at hlenM
      obtain ⟨k, A0, hA0, hA0ne, hnd, hqnEq⟩ := ih qn (by omega) hqn hqnNe
      refine ⟨k + 1, A0, hA0, hA0ne, hnd, ?_⟩
      apply qPoly_eq_of_normal_evalC hA (qPolyIsNormal_mul _ _)
      intro z
      have e1 := congrArg (fun p => evalQPolyComplex p z) hAeq
      have e2 := congrArg (fun p => evalQPolyComplex p z) hqnEq
      simp only [qPolyPow, evalQPolyComplex_mul] at e1 e2 ⊢; rw [e1, e2]; grind
    · refine ⟨0, A, hA, hAne, hdvd, ?_⟩
      apply qPoly_eq_of_normal_evalC hA (qPolyIsNormal_mul _ _)
      intro z; simp only [qPolyPow, evalQPolyComplex_mul, evalQPolyComplex_one, cMul_eq]; grind

private theorem qPoly_clear_denoms (H : FmpqPoly) (hH : qPolyIsNormal H) (hHne : H ≠ []) :
    ∃ (Hz : FmpzPoly) (α : Rat), α ≠ 0 ∧ zPolyIsPrimitive Hz ∧
      H = qPolyScale α (zPolyToQ Hz) := by
  have hex : ∀ (l : FmpqPoly), ∃ (d : Nat) (zs : FmpzPoly), 0 < d ∧
      l = zs.map fun c : Int => (c : Rat) / (d : Rat) := by
    intro l; induction l with
    | nil => exact ⟨1, [], by omega, rfl⟩
    | cons r rs ih =>
      obtain ⟨d, zs, hd, hrs⟩ := ih
      refine ⟨r.den * d, (r.num * (d : Int)) :: zs.map (fun c => c * (r.den : Int)),
        Nat.mul_pos r.den_pos hd, ?_⟩
      simp only [List.map_cons, List.map_map]
      congr 1
      · have hdn : (d : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
        have hrd : (r.den : Rat) ≠ 0 := rat_natCast_ne_zero (by have := r.den_pos; omega)
        have hself : (r.num : Rat) / (r.den : Rat) = r := by
          rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
        rw [Rat.intCast_mul, rat_intCast_natCast, Rat.natCast_mul]
        rw [Rat.div_def, Rat.inv_mul_rev]; rw [Rat.div_def] at hself; grind
      · rw [hrs]; apply List.map_congr_left; intro c _
        have hdn : (d : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
        have hrd : (r.den : Rat) ≠ 0 := rat_natCast_ne_zero (by have := r.den_pos; omega)
        dsimp only [Function.comp]
        rw [Rat.intCast_mul, rat_intCast_natCast, Rat.natCast_mul, Rat.div_def, Rat.div_def,
          Rat.inv_mul_rev]; grind
  obtain ⟨d, zs, hd, hzs⟩ := hex H
  have hzsN : zPolyNormalise zs ≠ [] := by
    intro h0; apply hHne
    have hEq : H = qPolyOfZPoly zs d := by rw [hH, hzs]; rfl
    rw [hEq]; unfold qPolyOfZPoly
    have hzero : ∀ i, (zs.map fun c : Int => (c : Rat) / (d : Rat)).getD i 0 = 0 := by
      intro i
      have hzi : zs.getD i 0 = 0 := by
        have := zPolyNormalise_getD zs i; rw [h0] at this; simpa using this.symm
      by_cases hi : i < zs.length
      · rw [list_getD_lt (by simp [hi]), List.getElem_map]
        rw [list_getD_lt hi] at hzi; rw [hzi]; rw [Rat.div_def]; simp
      · rw [list_getD_eq_zero_of_le (by simp; omega)]
    exact qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) qPolyIsNormal_nil fun i => by
      rw [qPolyNormalise_getD, hzero i]; rfl
  let Hz := zPolyPrimitivePart zs
  have hpr := zPolyPrimitivePart_props hzsN
  have hsc := zPolyScale_content_primitivePart zs; dsimp only at hsc
  let c : Int := if zPolyLead zs < 0 then -(zPolyContent zs : Int) else (zPolyContent zs : Int)
  have hcpos : 0 < zPolyContent zs := zPolyContent_pos hzsN
  have hcnz : c ≠ 0 := by dsimp only [c]; split <;> omega
  have hα : (c : Rat) / (d : Rat) ≠ 0 := by
    rw [Rat.div_def]
    exact rat_mul_ne_zero (rat_intCast_ne_zero hcnz)
      (rat_inv_ne_zero (rat_natCast_ne_zero (by omega)))
  refine ⟨Hz, (c : Rat) / (d : Rat), hα, hpr.1, ?_⟩
  have hEq : H = qPolyOfZPoly zs d := by rw [hH, hzs]; rfl
  rw [hEq]
  apply qPoly_eq_of_normal_evalC (qPolyOfZPoly_isNormal _ _) (qPolyIsNormal_scale _ _)
  intro z
  rw [evalQPolyComplex_ofZPoly, evalQPolyComplex_scale, ← evalZPolyComplex_eq_evalQPolyComplex]
  have h1 := congrArg (fun p => evalZPolyComplex p z) hsc
  rw [evalZPolyComplex_scale, evalZPolyComplex_normalise] at h1
  rw [← h1]
  simp only [cMul_eq]
  have hmul : CComplex.ofRat (1 / ((d : Int) : Rat)) *
      (CComplex.ofRat (c : Rat) * evalZPolyComplex Hz z) =
      (CComplex.ofRat (1 / ((d : Int) : Rat)) * CComplex.ofRat (c : Rat)) *
      evalZPolyComplex Hz z := by grind
  rw [hmul, ← CComplex.ofRat_mul_grind]
  congr 1; congr 1; rw [rat_intCast_natCast, Rat.div_def, Rat.div_def]; grind

private theorem zPolyDivides_of_qPolyDivides_prim {Hz A : FmpzPoly}
    (hprim : zPolyIsPrimitive Hz) (hdivQ : qPolyDivides (zPolyToQ Hz) (zPolyToQ A)) :
    zPolyDivides Hz A := by
  obtain ⟨q, hq⟩ := hdivQ
  by_cases hqZ : qPolyNormalise q = []
  · have hA0 : zPolyNormalise A = [] := by
      have h1 : qPolyNormalise (zPolyToQ A) = [] := by
        rw [hq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
        intro z; rw [evalQPolyComplex_mul, ← evalQPolyComplex_normalise q, hqZ,
          evalQPolyComplex_nil]; simp only [cMul_eq]; grind
      apply zPoly_eq_of_normal_evalC (zPolyIsNormal_normalise A) (show zPolyIsNormal [] from rfl)
      intro z
      rw [evalZPolyComplex_normalise, evalZPolyComplex_eq_evalQPolyComplex,
        ← evalQPolyComplex_normalise, h1, evalQPolyComplex_nil]; rfl
    exact ⟨[], by rw [hA0]; rfl⟩
  · obtain ⟨Qz, α, _, _, hqEq⟩ := qPoly_clear_denoms (qPolyNormalise q)
      (qPolyIsNormal_normalise q) hqZ
    have hdenPos : 0 < α.den := α.den_pos
    have hdenNe : (α.den : Int) ≠ 0 := by omega
    have hScale : zPolyScale (α.den : Int) A = zPolyMul (zPolyScale α.num Qz) Hz := by
      apply zPoly_eq_of_normal_evalC (zPolyIsNormal_scale _ _) (zPolyIsNormal_mul _ _)
      intro z
      have h1 := congrArg (fun p => evalQPolyComplex p z) hq
      have h2 := congrArg (fun p => evalQPolyComplex p z) hqEq
      rw [evalQPolyComplex_normalise, evalQPolyComplex_mul] at h1
      rw [evalQPolyComplex_normalise, evalQPolyComplex_scale] at h2
      rw [h2] at h1
      rw [evalZPolyComplex_scale, evalZPolyComplex_mul, evalZPolyComplex_scale,
        evalZPolyComplex_eq_evalQPolyComplex A, h1, evalZPolyComplex_eq_evalQPolyComplex Qz,
        evalZPolyComplex_eq_evalQPolyComplex Hz]
      simp only [cMul_eq]
      have hαEq : ((α.den : Int) : Rat) * α = (α.num : Rat) := by
        have hne : (α.den : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
        rw [rat_intCast_natCast, Rat.mul_comm]
        conv => lhs; arg 1; rw [← Rat.mkRat_self α, Rat.mkRat_eq_div]
        exact Rat.div_mul_cancel hne
      have hαC : CComplex.ofRat ((α.den : Int) : Rat) * CComplex.ofRat α =
          CComplex.ofRat (α.num : Rat) := by rw [← CComplex.ofRat_mul_grind, hαEq]
      have hassoc : CComplex.ofRat ((α.den : Int) : Rat) *
          (CComplex.ofRat α * evalQPolyComplex (zPolyToQ Qz) z * evalQPolyComplex (zPolyToQ Hz) z) =
          (CComplex.ofRat ((α.den : Int) : Rat) * CComplex.ofRat α) *
          evalQPolyComplex (zPolyToQ Qz) z * evalQPolyComplex (zPolyToQ Hz) z := by grind
      rw [hassoc, hαC]
    have hsd : zPolyDivides Hz (zPolyScale (α.den : Int) A) :=
      ⟨zPolyScale α.num Qz, by rw [← zPolyIsNormal_scale]; exact hScale⟩
    exact zPolyDivides_of_scale_divides hdenNe hprim hsd

private theorem qPolyDivides_of_zPolyDivides' {A B : FmpzPoly} (h : zPolyDivides A B) :
    qPolyDivides (zPolyToQ A) (zPolyToQ B) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨zPolyToQ q, ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
  intro z
  have h1 := congrArg (fun p => evalZPolyComplex p z) hq
  rw [evalZPolyComplex_normalise, evalZPolyComplex_mul] at h1
  rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, ← evalZPolyComplex_eq_evalQPolyComplex,
    ← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyComplex_eq_evalQPolyComplex, h1]; rfl

/-- **Squarefree Simple-Root Theorem:** if `P ≠ []` is normalized, `G = gcd(P, P')`, and
`Rad * G = P` with `Rad` normalized, then `Rad` has only simple complex roots
(`ZPolySimpleRoots`). -/
theorem zPoly_sqfree_simple_roots {P G Rad : FmpzPoly}
    (hPnorm : zPolyIsNormal P) (hPne : P ≠ [])
    (hG : zPolyIsGcd G P (zPolyDeriv P))
    (hRadNorm : zPolyIsNormal Rad) (hdiv : zPolyMul Rad G = P) :
    ZPolySimpleRoots Rad := by
  intro z hrz hdz
  have hRadNe : Rad ≠ [] := fun h0 => by rw [h0] at hdiv; exact hPne (hdiv.symm.trans rfl)
  have hGne : G ≠ [] := fun h0 => by rw [h0, zPolyMul_zero] at hdiv; exact hPne hdiv.symm
  let qP := zPolyToQ P; let qG := zPolyToQ G; let qR := zPolyToQ Rad
  have hqP : qPolyIsNormal qP := zPolyToQ_isNormal hPnorm
  have hqG : qPolyIsNormal qG := zPolyToQ_isNormal hG.1
  have hqR : qPolyIsNormal qR := zPolyToQ_isNormal hRadNorm
  have hqGne : qG ≠ [] := fun h0 => hGne (List.map_eq_nil_iff.mp h0)
  have hqRne : qR ≠ [] := fun h0 => hRadNe (List.map_eq_nil_iff.mp h0)
  have hqPeq : qP = qPolyMul qR qG := by
    apply qPoly_eq_of_normal_evalC hqP (qPolyIsNormal_mul _ _)
    intro w
    have h1 := congrArg (fun p => evalZPolyComplex p w) hdiv
    rw [evalZPolyComplex_mul] at h1
    simp only [qP, qR, qG, evalQPolyComplex_mul, ← evalZPolyComplex_eq_evalQPolyComplex]
    exact h1.symm
  obtain ⟨D, S, T, hD, hDR, hDR', hbez⟩ := qPoly_exists_bezout qR (qPolyDeriv qR) hqR
    (qPolyDeriv_isNormal qR)
  have hDz : evalQPolyComplex D z = 0 := by
    have h1 := congrArg (fun p => evalQPolyComplex p z) hbez
    rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul] at h1
    have hrC : evalQPolyComplex qR z = 0 := by
      dsimp [qR]; rw [← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyC_eq_evalZPolyComplex]
      exact hrz
    have hdC : evalQPolyComplex (qPolyDeriv qR) z = 0 := by
      dsimp [qR]; rw [qPolyDeriv_zPolyToQ, ← evalZPolyComplex_eq_evalQPolyComplex,
        ← evalZPolyC_eq_evalZPolyComplex]
      exact hdz
    rw [hrC, hdC] at h1; rw [h1]; grind
  have hDne : D ≠ [] := fun h0 => by
    obtain ⟨u, hu⟩ := hDR; rw [h0] at hu
    have : qPolyNormalise qR = [] := by
      rw [hu]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
      intro w; rw [evalQPolyComplex_mul, evalQPolyComplex_nil]; grind
    rw [← hqR] at this; exact hqRne this
  have hD2 : 2 ≤ D.length := by
    by_cases h1 : D.length ≤ 1
    · have hd1 : D.length = 1 := by have := List.length_pos_iff.mpr hDne; omega
      cases hDc : D with
      | nil => simp [hDc] at hd1
      | cons c cs =>
        cases cs with
        | cons _ _ => simp [hDc] at hd1
        | nil =>
          have hcnz : c ≠ 0 := by have := qPolyIsNormal_last_ne_zero hD hDne; simpa [hDc] using this
          rw [hDc, evalQPolyComplex_singleton] at hDz
          exact absurd (CReal.ofRat_inj.mp (congrArg Prod.fst hDz)) hcnz
    · omega
  obtain ⟨F, hF, hF2, hFD, hFir⟩ := qPoly_exists_irred_factor D hD hD2
  have hFne : F ≠ [] := fun h0 => by rw [h0] at hF2; simp at hF2
  have hFR : qPolyDivides F qR := qPolyDivides_trans' hFD hDR
  have hFR' : qPolyDivides F (qPolyDeriv qR) := qPolyDivides_trans' hFD hDR'
  obtain ⟨m, R0, hR0, hR0ne, hFR0, hReq⟩ := qPoly_factor_pow F qR hF hF2 hqR hqRne
  obtain ⟨k, G0, hG0, hG0ne, hFG0, hGeq⟩ := qPoly_factor_pow F qG hF hF2 hqG hqGne
  have hm2 : 2 ≤ m := by
    have hm1 : 1 ≤ m := by
      cases m with
      | zero =>
        have : qR = R0 := by
          rw [hReq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) hR0
          intro w; simp only [qPolyPow, evalQPolyComplex_mul, evalQPolyComplex_one, cMul_eq]; grind
        exact absurd (this ▸ hFR) hFR0
      | succ _ => omega
    by_cases hmEq1 : m = 1
    · subst hmEq1
      have hReq1 : qR = qPolyMul F R0 := by
        rw [hReq]; apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) (qPolyIsNormal_mul _ _)
        intro w; simp only [qPolyPow, evalQPolyComplex_mul, evalQPolyComplex_one, cMul_eq]; grind
      rw [hReq1, qPolyDeriv_mul] at hFR'
      have hFR'2 : qPolyDivides F (qPolyMul F (qPolyDeriv R0)) :=
        ⟨qPolyDeriv R0, by
          apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
          intro w
          rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul]; grind⟩
      have hFF'R0 : qPolyDivides F (qPolyMul (qPolyDeriv F) R0) := by
        obtain ⟨u1, hu1⟩ := hFR'; obtain ⟨u2, hu2⟩ := hFR'2
        refine ⟨qPolySub u1 u2, ?_⟩
        apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
        intro w
        have e1 := congrArg (fun p => evalQPolyComplex p w) hu1
        have e2 := congrArg (fun p => evalQPolyComplex p w) hu2
        rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_mul,
          evalQPolyComplex_mul, evalQPolyComplex_mul] at e1
        rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul] at e2
        rw [evalQPolyComplex_normalise, evalQPolyComplex_mul, evalQPolyComplex_mul,
          evalQPolyComplex_sub]
        simp only [cAdd_eq, cSub_eq, cMul_eq] at e1 e2 ⊢; grind
      have hndF' : ¬ qPolyDivides F (qPolyDeriv F) := by
        intro hdivF'
        obtain ⟨hneF', hltF'⟩ := qPolyDeriv_ne_nil hF hF2
        have hle := qPolyDivides_length_le hF (qPolyDeriv_isNormal F) hneF' hdivF'
        omega
      have hcop := qPoly_irred_coprime_of_not_dvd hF hF2 hFir (qPolyDeriv_isNormal F) hndF'
      exact absurd (qPolyDivides_coprime_mul hcop hFF'R0) hFR0
    · omega
  let H := qPolyMul (qPolyPow F (k + m - 1)) G0
  have hHnorm : qPolyIsNormal H := qPolyIsNormal_mul _ _
  have hHne : H ≠ [] := by
    have hlen := qPolyMul_length_eq (qPolyPow_isNormal F (k + m - 1)) hG0
      (qPolyPow_ne_nil hF hFne (k + m - 1)) hG0ne
    intro h0; change qPolyMul (qPolyPow F (k + m - 1)) G0 = [] at h0; rw [h0] at hlen; simp at hlen
    have := List.length_pos_iff.mpr (qPolyPow_ne_nil hF hFne (k + m - 1))
    have := List.length_pos_iff.mpr hG0ne; omega
  have hPfac : qP = qPolyMul (qPolyPow F (k + m)) (qPolyMul R0 G0) := by
    apply qPoly_eq_of_normal_evalC hqP (qPolyIsNormal_mul _ _)
    intro w
    have hpowAdd : ∀ a b : Nat, evalQPolyComplex (qPolyPow F (a + b)) w =
        evalQPolyComplex (qPolyPow F a) w * evalQPolyComplex (qPolyPow F b) w := by
      intro a b; induction a with
      | zero => simp only [Nat.zero_add, qPolyPow, evalQPolyComplex_one]; grind
      | succ j ihj =>
        rw [Nat.succ_add]; simp only [qPolyPow, evalQPolyComplex_mul, cMul_eq, ihj]; grind
    have e1 := congrArg (fun p => evalQPolyComplex p w) hqPeq
    have e2 := congrArg (fun p => evalQPolyComplex p w) hReq
    have e3 := congrArg (fun p => evalQPolyComplex p w) hGeq
    rw [evalQPolyComplex_mul] at e1 e2 e3
    rw [e1, e2, e3, evalQPolyComplex_mul, evalQPolyComplex_mul, hpowAdd]
    simp only [cMul_eq]; grind
  have hHP : qPolyDivides H qP := by
    refine ⟨qPolyMul F R0, ?_⟩
    apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
    intro w
    have hpowS : evalQPolyComplex (qPolyPow F (k + m)) w =
        evalQPolyComplex F w * evalQPolyComplex (qPolyPow F (k + m - 1)) w := by
      have hk : k + m = (k + m - 1) + 1 := by omega
      conv => lhs; rw [hk]
      simp only [qPolyPow, evalQPolyComplex_mul, cMul_eq]
    have e1 := congrArg (fun p => evalQPolyComplex p w) hPfac
    rw [evalQPolyComplex_normalise, e1]
    dsimp [H]; simp only [evalQPolyComplex_mul, cMul_eq, hpowS]; grind
  have hFkmP' : qPolyDivides (qPolyPow F (k + m - 1)) (qPolyDeriv qP) := by
    rw [hPfac, qPolyDeriv_mul]
    apply qPolyDivides_add'
    · exact qPolyDivides_mul_right' _ (qPolyPow_deriv_divides F (k + m) (by omega))
    · have hpowD : qPolyDivides (qPolyPow F (k + m - 1)) (qPolyPow F (k + m)) := by
        refine ⟨F, ?_⟩
        apply qPoly_eq_of_normal_evalC (qPolyIsNormal_normalise _) (qPolyIsNormal_mul _ _)
        intro w
        have hk : k + m = (k + m - 1) + 1 := by omega
        rw [evalQPolyComplex_normalise, evalQPolyComplex_mul]
        conv => lhs; rw [hk]
        simp only [qPolyPow, evalQPolyComplex_mul]
      exact qPolyDivides_mul_right' _ hpowD
  have hG0P' : qPolyDivides G0 (qPolyDeriv qP) := by
    have hG0G : qPolyDivides G0 qG := ⟨qPolyPow F k, by rw [← hqG, hGeq]⟩
    have hGP' : qPolyDivides qG (qPolyDeriv qP) := by
      dsimp [qP, qG]; rw [qPolyDeriv_zPolyToQ]
      exact qPolyDivides_of_zPolyDivides' hG.2.2.2.1
    exact qPolyDivides_trans' hG0G hGP'
  have hcopFG0 := qPoly_irred_coprime_of_not_dvd hF hF2 hFir hG0 hFG0
  have hHP' : qPolyDivides H (qPolyDeriv qP) :=
    qPolyDivides_coprime_both (qPolyPow_coprime (k + m - 1) hcopFG0) hFkmP' hG0P'
  obtain ⟨Hz, α, hα, hHzPrim, hHeq⟩ := qPoly_clear_denoms H hHnorm hHne
  have hHzP : zPolyDivides Hz P :=
    zPolyDivides_of_qPolyDivides_prim hHzPrim
      ((qPolyDivides_scale_left hα (d := zPolyToQ Hz) (a := qP)).mp (hHeq ▸ hHP))
  have hHzP' : zPolyDivides Hz (zPolyDeriv P) := by
    apply zPolyDivides_of_qPolyDivides_prim hHzPrim
    have h1 := (qPolyDivides_scale_left hα (d := zPolyToQ Hz) (a := qPolyDeriv qP)).mp (hHeq ▸ hHP')
    rwa [qPolyDeriv_zPolyToQ] at h1
  have hHzG : zPolyDivides Hz G := hG.2.2.2.2 Hz hHzP hHzP'
  have hHG : qPolyDivides H qG := by
    rw [hHeq]
    exact (qPolyDivides_scale_left hα (d := zPolyToQ Hz) (a := qG)).mpr
      (qPolyDivides_of_zPolyDivides' hHzG)
  have hleHG := qPolyDivides_length_le hHnorm hqG hqGne hHG
  have hHlen : H.length = (k + m - 1) * (F.length - 1) + G0.length := by
    have h1 := qPolyMul_length_eq (qPolyPow_isNormal F (k + m - 1)) hG0
      (qPolyPow_ne_nil hF hFne (k + m - 1)) hG0ne
    rw [qPolyPow_length hF hFne] at h1
    change (qPolyMul (qPolyPow F (k + m - 1)) G0).length = _; omega
  have hGlen : qG.length = k * (F.length - 1) + G0.length := by
    have h1 := qPolyMul_length_eq (qPolyPow_isNormal F k) hG0 (qPolyPow_ne_nil hF hFne k) hG0ne
    rw [← hGeq, qPolyPow_length hF hFne] at h1; omega
  rw [hHlen, hGlen] at hleHG
  have hmul : (k + m - 1) * (F.length - 1) ≤ k * (F.length - 1) := by omega
  have hle_km : k + m - 1 ≤ k := Nat.le_of_mul_le_mul_right hmul (by omega)
  omega

theorem zPoly_gcd_const_simple_roots {P G : FmpzPoly}
    (hPnorm : zPolyIsNormal P) (hPne : P ≠ [])
    (hG : zPolyIsGcd G P (zPolyDeriv P)) (hG1 : G.length ≤ 1) :
    ZPolySimpleRoots P := by
  have hGne : G ≠ [] := fun h0 => by
    obtain ⟨q, hq⟩ := hG.2.2.1; rw [h0, zPolyMul_zero] at hq
    rw [← hPnorm] at hq; exact hPne hq
  have hGpos : 0 < zPolyLead G := by rcases hG.2.1 with h0 | hpos; exact absurd h0 hGne; exact hpos
  have hGeq : G = [zPolyLead G] := by
    cases hGc : G with
    | nil => exact absurd hGc hGne
    | cons c cs =>
      cases cs with
      | cons _ _ => rw [hGc] at hG1; simp at hG1
      | nil =>
        have hl : zPolyLead [c] = c := by
          have := zPolyLead_eq_getD (hGc ▸ hG.1) (by simp); simpa using this
        rw [hl]
  let c := zPolyLead G
  obtain ⟨Rad, hRad⟩ := hG.2.2.1
  have hPeq : zPolyScale c Rad = P := by
    rw [hPnorm, hRad, hGeq]
    apply zPoly_eq_of_normal_evalC (zPolyIsNormal_scale _ _) (zPolyIsNormal_mul _ _)
    intro z
    rw [evalZPolyComplex_scale, evalZPolyComplex_mul]
    have h1 : evalZPolyComplex [c] z = CComplex.ofRat (c : Rat) := by
      unfold evalZPolyComplex evalComplexPoly; simp; change _ + z * 0 = _; grind
    rw [h1]; grind
  have hsimp := zPoly_sqfree_simple_roots hPnorm hPne hG (zPolyIsNormal_normalise Rad)
    (by rw [zPolyMul_normalise_left, ← hRad, ← hPnorm])
  intro z hpz hdz
  have hcC : CComplex.ofRat (c : Rat) ≠ 0 := fun h0 =>
    Rat.ne_of_gt (Rat.intCast_pos.mpr hGpos) (CReal.ofRat_inj.mp (congrArg Prod.fst h0))
  have hRz : evalZPolyC (zPolyNormalise Rad) z = (0, 0) := by
    rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_normalise]
    have h1 := congrArg (fun p => evalZPolyComplex p z) hPeq
    rw [evalZPolyComplex_scale, ← evalZPolyC_eq_evalZPolyComplex P, hpz] at h1
    rcases CComplex.cMul_eq_zero_iff.mp h1 with h | h
    · exact absurd h hcC
    · exact h
  have hRdz : evalZPolyC (zPolyDeriv (zPolyNormalise Rad)) z = (0, 0) := by
    have hP'eq : zPolyDeriv P = zPolyScale c (zPolyDeriv (zPolyNormalise Rad)) := by
      apply zPoly_eq_of_normal_getD (zPolyDeriv_isNormal P) (zPolyIsNormal_scale _ _)
      intro i
      rw [zPolyDeriv_getD, zPolyScale_getD, zPolyDeriv_getD, zPolyNormalise_getD]
      have hget := congrArg (fun p => p.getD (i + 1) 0) hPeq
      rw [zPolyScale_getD] at hget; rw [← hget]; grind
    have h1 := congrArg (fun p => evalZPolyComplex p z) hP'eq
    rw [evalZPolyComplex_scale, ← evalZPolyC_eq_evalZPolyComplex, hdz] at h1
    rw [evalZPolyC_eq_evalZPolyComplex]
    rcases CComplex.cMul_eq_zero_iff.mp h1.symm with h | h
    · exact absurd h hcC
    · exact h
  exact hsimp z hRz hRdz

theorem zPolyPrimitivePart_simple_roots {P : FmpzPoly} (h : ZPolySimpleRoots P) :
    ZPolySimpleRoots (zPolyPrimitivePart P) := by
  by_cases hN : zPolyNormalise P = []
  · exfalso
    have hP0 : evalZPolyC P (0, 0) = (0, 0) := by
      rw [evalZPolyC_eq_evalZPolyComplex, ← evalZPolyComplex_normalise, hN]; rfl
    have hD0 : zPolyDeriv P = [] := by
      apply zPoly_eq_of_normal_getD (zPolyDeriv_isNormal P) (show zPolyIsNormal [] from rfl)
      intro i; rw [zPolyDeriv_getD]
      have h0 : P.getD (i + 1) 0 = 0 := by
        have := zPolyNormalise_getD P (i + 1); rw [hN] at this; simpa using this.symm
      rw [h0]; simp
    exact h (0, 0) hP0 (by rw [hD0]; rfl)
  · have hsc := zPolyScale_content_primitivePart P; dsimp only at hsc
    let c : Int := if zPolyLead P < 0 then -(zPolyContent P : Int) else (zPolyContent P : Int)
    have hcpos : 0 < zPolyContent P := zPolyContent_pos hN
    have hcnz : c ≠ 0 := by dsimp only [c]; split <;> omega
    intro z hrz hdz
    have hpz : evalZPolyC P z = (0, 0) := by
      rw [evalZPolyC_eq_evalZPolyComplex] at hrz ⊢
      exact (zPolyPrimitivePart_root_iff z).mp hrz
    have hpdz : evalZPolyC (zPolyDeriv P) z = (0, 0) := by
      have hP'eq : zPolyDeriv P = zPolyScale c (zPolyDeriv (zPolyPrimitivePart P)) := by
        apply zPoly_eq_of_normal_getD (zPolyDeriv_isNormal P) (zPolyIsNormal_scale _ _)
        intro i
        rw [zPolyDeriv_getD, zPolyScale_getD, zPolyDeriv_getD]
        have hget := congrArg (fun p => p.getD (i + 1) 0) hsc
        rw [zPolyNormalise_getD, zPolyScale_getD] at hget; rw [← hget]; grind
      rw [hP'eq, evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_scale,
        ← evalZPolyC_eq_evalZPolyComplex, hdz]
      change _ * (0 : CComplex) = 0; grind
    exact h z hpz hpdz

theorem zPoly_sqfree_length_ge_two {P G Rad : FmpzPoly}
    (hPnorm : zPolyIsNormal P) (hP2 : 2 ≤ P.length)
    (hG : zPolyIsGcd G P (zPolyDeriv P))
    (hRadNorm : zPolyIsNormal Rad) (hdiv : zPolyMul Rad G = P) :
    2 ≤ Rad.length := by
  have hPne : P ≠ [] := fun h0 => by rw [h0] at hP2; simp at hP2
  have hRadNe : Rad ≠ [] := fun h0 => by rw [h0] at hdiv; exact hPne (hdiv.symm.trans rfl)
  have hGne : G ≠ [] := fun h0 => by rw [h0, zPolyMul_zero] at hdiv; exact hPne hdiv.symm
  have hDne : zPolyDeriv P ≠ [] := by
    have hlast := zPolyIsNormal_last_ne_zero hPnorm hPne
    have hd := zPolyDeriv_getD P (P.length - 2)
    rw [show P.length - 2 + 1 = P.length - 1 by omega] at hd
    intro h0; rw [h0] at hd; simp at hd
    exact Int.mul_ne_zero (by omega : ((P.length - 1 : Nat) : Int) ≠ 0) hlast hd.symm
  have hDlen : (zPolyDeriv P).length < P.length := by
    cases P with
    | nil => simp at hP2
    | cons _ cs =>
      unfold zPolyDeriv
      have h1 := zPolyNormalise_length_le (zPolyDerivAux 1 cs)
      have h2 : ∀ (idx : Nat) (l : FmpzPoly), (zPolyDerivAux idx l).length = l.length := by
        intro idx l; induction l generalizing idx with
        | nil => rfl | cons _ _ ih => simp [zPolyDerivAux, ih]
      rw [h2] at h1; simp only [List.length_cons]; omega
  have hGle : G.length ≤ (zPolyDeriv P).length := by
    have hq := qPolyDivides_length_le (zPolyToQ_isNormal hG.1)
      (zPolyToQ_isNormal (zPolyDeriv_isNormal P))
      (fun h0 => hDne (List.map_eq_nil_iff.mp h0))
      (qPolyDivides_of_zPolyDivides' hG.2.2.2.1)
    simpa [zPolyToQ] using hq
  have hmulLen : (zPolyMul Rad G).length = Rad.length + G.length - 1 := by
    have hqEq : zPolyToQ (zPolyMul Rad G) = qPolyMul (zPolyToQ Rad) (zPolyToQ G) := by
      apply qPoly_eq_of_normal_evalC (zPolyToQ_isNormal (zPolyIsNormal_mul _ _))
        (qPolyIsNormal_mul _ _)
      intro w; rw [evalQPolyComplex_mul, ← evalZPolyComplex_eq_evalQPolyComplex,
        ← evalZPolyComplex_eq_evalQPolyComplex, ← evalZPolyComplex_eq_evalQPolyComplex,
        evalZPolyComplex_mul]; rfl
    have hqLen := qPolyMul_length_eq (zPolyToQ_isNormal hRadNorm) (zPolyToQ_isNormal hG.1)
      (fun h0 => hRadNe (List.map_eq_nil_iff.mp h0))
      (fun h0 => hGne (List.map_eq_nil_iff.mp h0))
    rw [← hqEq] at hqLen; simpa [zPolyToQ] using hqLen
  rw [hdiv] at hmulLen; omega

/-! ## 4. Power-of-Two Cauchy Real-Root Bound (`qqbar_cauchy_bound_pow2_sound`) -/

theorem natBitLen_two_pow_gt (n : Nat) : n < 2 ^ natBitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natBitLen
    by_cases h0 : n = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hsub := ih (n / 2) (Nat.div_lt_self (by omega) (by decide))
      rw [Nat.pow_add, Nat.pow_one]; omega

private def rSumC (f : Nat → CReal) : Nat → CReal
  | 0 => 0
  | n + 1 => rSumC f n + f n

private theorem cReal_mul_pos {x y : CReal} (hx : (0 : CReal) < x) (hy : (0 : CReal) < y) :
    (0 : CReal) < x * y := by
  have h := CReal.mul_lt_mul_of_pos_right hx hy
  rwa [CReal.zero_mul] at h

private theorem cReal_pow_pos {x : CReal} (hx : (0 : CReal) < x) (n : Nat) :
    (0 : CReal) < cRealPow x n := by
  induction n with
  | zero => exact (CReal.ofRat_lt_iff 0 1).mpr (by decide)
  | succ k ih => exact cReal_mul_pos hx ih

private theorem cReal_geom_sum_eq (x : CReal) (n : Nat) :
    (x - 1) * rSumC (fun k => cRealPow x k) n = cRealPow x n - 1 := by
  induction n with
  | zero => change (x - 1) * 0 = 1 - 1; grind
  | succ k ih =>
    simp only [rSumC]; change (x - 1) * (rSumC (fun k => cRealPow x k) k + cRealPow x k) =
      x * cRealPow x k - 1
    grind

private theorem evalZPolyC_real_fst_decomp (P : FmpzPoly) (r : CReal) :
    (evalZPolyC P (r, 0)).1 =
      rSumC (fun i => CReal.ofRat (P.getD i 0 : Rat) * cRealPow r i) P.length := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    have hshift : ∀ (n : Nat) (f : Nat → CReal),
        rSumC f (n + 1) = f 0 + rSumC (fun i => f (i + 1)) n := by
      intro n f; induction n with
      | zero => simp [rSumC]; grind
      | succ j ihj =>
        change rSumC f (j + 1) + f (j + 1) = f 0 + (rSumC (fun i => f (i + 1)) j + f (j + 1))
        rw [ihj]; grind
    have hmulR : ∀ (n : Nat) (f : Nat → CReal),
        r * rSumC f n = rSumC (fun i => r * f i) n := by
      intro n f; induction n with
      | zero => simp [rSumC]; grind
      | succ j ihj => simp only [rSumC]; rw [← ihj]; grind
    have hcongr : ∀ (n : Nat) (f g : Nat → CReal), (∀ i, i < n → f i = g i) →
        rSumC f n = rSumC g n := by
      intro n f g h; induction n with
      | zero => rfl
      | succ j ihj => simp only [rSumC, ihj fun i hi => h i (by omega), h j (by omega)]
    unfold evalZPolyC
    change CReal.ofRat (c : Rat) + (r * (evalZPolyC cs (r, 0)).1 - 0 * (evalZPolyC cs (r, 0)).2) = _
    rw [ih, List.length_cons, hshift]
    have h0 : CReal.ofRat ((c :: cs).getD 0 0 : Rat) * cRealPow r 0 = CReal.ofRat (c : Rat) := by
      change CReal.ofRat (c : Rat) * 1 = _; grind
    rw [h0, show r * rSumC (fun i => CReal.ofRat (cs.getD i 0 : Rat) * cRealPow r i) cs.length -
      0 * (evalZPolyC cs (r, 0)).2 =
      r * rSumC (fun i => CReal.ofRat (cs.getD i 0 : Rat) * cRealPow r i) cs.length by grind]
    rw [hmulR]; congr 1
    apply hcongr; intro i _
    change r * (CReal.ofRat (cs.getD i 0 : Rat) * cRealPow r i) =
      CReal.ofRat (cs.getD i 0 : Rat) * (r * cRealPow r i)
    grind

private theorem cRealAbs_le_of_bounds {x B : CReal} (h1 : -B ≤ x) (h2 : x ≤ B) :
    cRealAbs x ≤ B := by
  unfold cRealAbs; split
  · exact h2
  · grind

private theorem cReal_abs_pow (r : CReal) (n : Nat) :
    cRealAbs (cRealPow r n) = cRealPow (cRealAbs r) n := by
  induction n with
  | zero =>
    change cRealAbs 1 = 1
    exact cRealAbs_eq_of_nonneg ((CReal.ofRat_le_iff 0 1).mpr (by decide))
  | succ k ih =>
    change cRealAbs (r * cRealPow r k) = cRealAbs r * cRealPow (cRealAbs r) k
    rw [← ih]
    rcases CReal.le_total 0 r with hr | hr <;> rcases CReal.le_total 0 (cRealPow r k) with hp | hp
    · rw [cRealAbs_eq_of_nonneg hr, cRealAbs_eq_of_nonneg hp,
        cRealAbs_eq_of_nonneg (CReal.mul_nonneg hr hp)]
    · have hnp : 0 ≤ -cRealPow r k := by grind
      have hmp : r * cRealPow r k ≤ 0 := by have := CReal.mul_nonneg hr hnp; grind
      rw [cRealAbs_eq_of_nonneg hr, cRealAbs_eq_of_nonpos hp, cRealAbs_eq_of_nonpos hmp]; grind
    · have hnr : 0 ≤ -r := by grind
      have hmp : r * cRealPow r k ≤ 0 := by have := CReal.mul_nonneg hnr hp; grind
      rw [cRealAbs_eq_of_nonpos hr, cRealAbs_eq_of_nonneg hp, cRealAbs_eq_of_nonpos hmp]; grind
    · have hnr : 0 ≤ -r := by grind
      have hnp : 0 ≤ -cRealPow r k := by grind
      have hmp : 0 ≤ r * cRealPow r k := by have := CReal.mul_nonneg hnr hnp; grind
      rw [cRealAbs_eq_of_nonpos hr, cRealAbs_eq_of_nonpos hp, cRealAbs_eq_of_nonneg hmp]; grind

/-- **Cauchy Bound Soundness:** `B = 2^(bitlen(mx / lc + 2))` strictly bounds every real root of
`P` (`2 ≤ P.length`, `0 < lc`, `∀ k < deg, |c_k| ≤ mx`). -/
theorem qqbar_cauchy_bound_pow2_sound {P : FmpzPoly} {zmx : Int}
    (hnorm : zPolyIsNormal P) (hP2 : 2 ≤ P.length) (hlc : 0 < zPolyLead P)
    (hmx0 : 0 ≤ zmx) (hmx : ∀ k, k < P.length - 1 → (P.getD k 0).natAbs ≤ zmx.natAbs) :
    let q := zmx.ediv (zPolyLead P)
    let bnd := q + 2
    let B : Int := (2 ^ natBitLen bnd.natAbs : Nat)
    IsCauchyBound P B := by
  intro q bnd B
  have hq0 : 0 ≤ q := Int.ediv_nonneg hmx0 (by omega)
  have hbnd0 : 0 ≤ bnd := by dsimp [bnd]; omega
  have hBgt : bnd < B := by
    have h1 : bnd.natAbs < 2 ^ natBitLen bnd.natAbs := natBitLen_two_pow_gt bnd.natAbs
    have h2 : (bnd.natAbs : Int) < ((2 ^ natBitLen bnd.natAbs : Nat) : Int) :=
      Int.ofNat_lt.mpr h1
    have h3 : (bnd.natAbs : Int) = bnd := Int.natAbs_of_nonneg hbnd0
    dsimp [B]; rw [← h3]; exact h2
  have hBpos : 0 < B := by dsimp [bnd] at hBgt; omega
  refine ⟨hBpos, fun r hroot => ?_⟩
  have hlc_eq : P.getD (P.length - 1) 0 = zPolyLead P :=
    (zPolyLead_eq_getD hnorm (fun h0 => by rw [h0] at hP2; simp at hP2)).symm
  have hB_ineq : (zmx : Rat) < ((B - 1 : Int) : Rat) * (zPolyLead P : Rat) := by
    have hdiv : zmx < (q + 1) * zPolyLead P := by
      have hmod := Int.emod_lt_of_pos zmx hlc
      have hdm := Int.mul_ediv_add_emod zmx (zPolyLead P)
      have hmul : (q + 1) * zPolyLead P = zPolyLead P * (zmx / zPolyLead P) + zPolyLead P := by
        dsimp [q]; rw [Int.add_mul, Int.one_mul, Int.mul_comm]; rfl
      omega
    have hmul : (q + 1) * zPolyLead P ≤ (B - 1) * zPolyLead P :=
      Int.mul_le_mul_of_nonneg_right (by dsimp [bnd] at hBgt; omega) (by omega)
    have := Rat.intCast_lt_intCast.mpr (show zmx < (B - 1) * zPolyLead P by omega)
    rwa [Rat.intCast_mul] at this
  have habs_lt : cRealAbs r < CReal.ofRat (B : Rat) := by
    apply Classical.byContradiction; intro hnot
    have hge : CReal.ofRat (B : Rat) ≤ cRealAbs r := by grind
    have h1B : (1 : CReal) < CReal.ofRat (B : Rat) :=
      (CReal.ofRat_lt_iff 1 (B : Rat)).mpr (by
        have h1 : (1 : Int) < B := by dsimp [bnd] at hBgt; omega
        exact Rat.intCast_lt_intCast.mpr h1)
    have h1lt : (1 : CReal) < cRealAbs r := by grind
    have hgt0 : (0 : CReal) < cRealAbs r := by have := CReal.zero_lt_one; grind
    let d := P.length - 1
    let tail := rSumC (fun i => CReal.ofRat (P.getD i 0 : Rat) * cRealPow r i) d
    have hdecomp := evalZPolyC_real_fst_decomp P r
    have hlenS : P.length = d + 1 := by omega
    rw [hlenS] at hdecomp
    have hfst0 : (evalZPolyC P (r, 0)).1 = 0 := congrArg Prod.fst hroot
    rw [hfst0] at hdecomp
    simp only [rSumC] at hdecomp
    change 0 = tail + CReal.ofRat (P.getD d 0 : Rat) * cRealPow r d at hdecomp
    rw [hlc_eq] at hdecomp
    have hsum_le : ∀ n : Nat, n ≤ d →
        let s := rSumC (fun i => CReal.ofRat (P.getD i 0 : Rat) * cRealPow r i) n;
        let g := rSumC (fun i => cRealPow (cRealAbs r) i) n;
        -(CReal.ofRat (zmx : Rat) * g) ≤ s ∧ s ≤ CReal.ofRat (zmx : Rat) * g := by
      intro n; induction n with
      | zero =>
        intro _; dsimp only [rSumC]; change -(CReal.ofRat (zmx : Rat) * 0) ≤ (0 : CReal) ∧
          (0 : CReal) ≤ CReal.ofRat (zmx : Rat) * 0; exact ⟨by grind, by grind⟩
      | succ k ihk =>
        intro hk
        obtain ⟨hl, hu⟩ := ihk (by omega)
        have hck : (P.getD k 0).natAbs ≤ zmx.natAbs := hmx k (by omega)
        have hcr1 : CReal.ofRat (-zmx : Rat) ≤ CReal.ofRat (P.getD k 0 : Rat) :=
          (CReal.ofRat_le_iff _ _).mpr (by
            rw [← Rat.intCast_neg]; exact Rat.intCast_le_intCast.mpr (by omega))
        have hcr2 : CReal.ofRat (P.getD k 0 : Rat) ≤ CReal.ofRat (zmx : Rat) :=
          (CReal.ofRat_le_iff _ _).mpr (Rat.intCast_le_intCast.mpr (by omega))
        have hpow_le : -cRealPow (cRealAbs r) k ≤ cRealPow r k ∧
            cRealPow r k ≤ cRealPow (cRealAbs r) k := by
          rw [← cReal_abs_pow]; unfold cRealAbs; split
          · exact ⟨by have := cReal_pow_pos hgt0 k; grind, CReal.le_refl _⟩
          · exact ⟨by grind, by have := CReal.le_total 0 (cRealPow r k); grind⟩
        have hterm : -(CReal.ofRat (zmx : Rat) * cRealPow (cRealAbs r) k) ≤
            CReal.ofRat (P.getD k 0 : Rat) * cRealPow r k ∧
            CReal.ofRat (P.getD k 0 : Rat) * cRealPow r k ≤
            CReal.ofRat (zmx : Rat) * cRealPow (cRealAbs r) k := by
          have hzn : (0 : CReal) ≤ CReal.ofRat (zmx : Rat) :=
            (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr hmx0)
          rcases CReal.le_total 0 (cRealPow r k) with hp | hp
          · have h1 := CReal.mul_le_mul_of_nonneg_right hcr1 hp
            have h2 := CReal.mul_le_mul_of_nonneg_right hcr2 hp
            have h3 := CReal.mul_le_mul_of_nonneg_left hpow_le.2 hzn
            rw [CReal.ofRat_neg] at h1; exact ⟨by grind, by grind⟩
          · have hnp : 0 ≤ -cRealPow r k := by grind
            have h1 := CReal.mul_le_mul_of_nonneg_right hcr1 hnp
            have h2 := CReal.mul_le_mul_of_nonneg_right hcr2 hnp
            have h3 := CReal.mul_le_mul_of_nonneg_left
              (show -cRealPow r k ≤ cRealPow (cRealAbs r) k by grind) hzn
            rw [CReal.ofRat_neg] at h1; exact ⟨by grind, by grind⟩
        dsimp only at hl hu ⊢
        simp only [rSumC]; exact ⟨by grind, by grind⟩
    obtain ⟨htL, htU⟩ := hsum_le d (Nat.le_refl d)
    have htail_abs : cRealAbs tail ≤ CReal.ofRat (zmx : Rat) *
        rSumC (fun i => cRealPow (cRealAbs r) i) d :=
      cRealAbs_le_of_bounds htL htU
    have hgeom := cReal_geom_sum_eq (cRealAbs r) d
    have hrm1 : (0 : CReal) < cRealAbs r - 1 := by grind
    have hmul_tail :=
      CReal.mul_le_mul_of_nonneg_left htail_abs (by grind : (0 : CReal) ≤ cRealAbs r - 1)
    have hrearr : (cRealAbs r - 1) * (CReal.ofRat (zmx : Rat) *
        rSumC (fun i => cRealPow (cRealAbs r) i) d) =
        CReal.ofRat (zmx : Rat) * (cRealPow (cRealAbs r) d - 1) := by
      have : (cRealAbs r - 1) * (CReal.ofRat (zmx : Rat) *
          rSumC (fun i => cRealPow (cRealAbs r) i) d) =
          CReal.ofRat (zmx : Rat) * ((cRealAbs r - 1) *
          rSumC (fun i => cRealPow (cRealAbs r) i) d) := by grind
      rw [this, hgeom]
    rw [hrearr] at hmul_tail
    have htail_eq : tail = -(CReal.ofRat (zPolyLead P : Rat) * cRealPow r d) := by grind
    have htail_abs_eq : cRealAbs tail =
        CReal.ofRat (zPolyLead P : Rat) * cRealPow (cRealAbs r) d := by
      rw [htail_eq]
      have hnegAbs : ∀ u : CReal, cRealAbs (-u) = cRealAbs u := fun u => by
        rcases CReal.le_total 0 u with hu | hu
        · rw [cRealAbs_eq_of_nonneg hu, cRealAbs_eq_of_nonpos (by grind)]; grind
        · rw [cRealAbs_eq_of_nonpos hu, cRealAbs_eq_of_nonneg (by grind)]
      rw [hnegAbs]
      have hlcR : (0 : CReal) ≤ CReal.ofRat (zPolyLead P : Rat) :=
        (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by omega))
      rw [← cReal_abs_pow]
      rcases CReal.le_total 0 (cRealPow r d) with hp | hp
      · rw [cRealAbs_eq_of_nonneg hp, cRealAbs_eq_of_nonneg (CReal.mul_nonneg hlcR hp)]
      · have hnp : 0 ≤ -cRealPow r d := by grind
        have hmp : CReal.ofRat (zPolyLead P : Rat) * cRealPow r d ≤ 0 := by
          have := CReal.mul_nonneg hlcR hnp; grind
        rw [cRealAbs_eq_of_nonpos hp, cRealAbs_eq_of_nonpos hmp]; grind
    rw [htail_abs_eq] at hmul_tail
    have hBineqC : CReal.ofRat (zmx : Rat) <
        (cRealAbs r - 1) * CReal.ofRat (zPolyLead P : Rat) := by
      have h1 : CReal.ofRat (zmx : Rat) <
          CReal.ofRat (((B - 1 : Int) : Rat) * (zPolyLead P : Rat)) :=
        (CReal.ofRat_lt_iff _ _).mpr hB_ineq
      have h2 : CReal.ofRat ((B - 1 : Int) : Rat) ≤ cRealAbs r - 1 := by
        rw [Rat.intCast_sub, CReal.ofRat_sub]; change CReal.ofRat (B : Rat) - 1 ≤ _; grind
      have h3 := CReal.mul_le_mul_of_nonneg_right h2
        ((CReal.ofRat_le_iff 0 (zPolyLead P : Rat)).mpr (Rat.intCast_nonneg.mpr (by omega)))
      rw [CReal.ofRat_mul] at h1
      have h1' : CReal.ofRat (zmx : Rat) ≤ CReal.ofRat ((B - 1 : Int) : Rat) *
          CReal.ofRat (zPolyLead P : Rat) ∧
          ¬ CReal.ofRat ((B - 1 : Int) : Rat) * CReal.ofRat (zPolyLead P : Rat) ≤
            CReal.ofRat (zmx : Rat) := (CReal.lt_iff _ _).mp h1
      exact (CReal.lt_iff _ _).mpr
        ⟨CReal.le_trans h1'.1 h3, fun hle => h1'.2 (CReal.le_trans h3 hle)⟩
    have hstrict := CReal.mul_lt_mul_of_pos_right hBineqC (cReal_pow_pos hgt0 d)
    have hzn : (0 : CReal) ≤ CReal.ofRat (zmx : Rat) :=
      (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr hmx0)
    have hlt1 := CReal.mul_le_mul_of_nonneg_left
      (show cRealPow (cRealAbs r) d - 1 ≤ cRealPow (cRealAbs r) d by grind) hzn
    have hleAll := CReal.le_trans hmul_tail hlt1
    have hst' := (CReal.lt_iff _ _).mp hstrict
    have heqR : (cRealAbs r - 1) * CReal.ofRat (zPolyLead P : Rat) * cRealPow (cRealAbs r) d =
        (cRealAbs r - 1) * (CReal.ofRat (zPolyLead P : Rat) * cRealPow (cRealAbs r) d) := by grind
    rw [heqR] at hst'
    exact hst'.2 hleAll
  unfold cRealAbs at habs_lt
  rw [Rat.intCast_neg, CReal.ofRat_neg]
  have hposB : (0 : CReal) < CReal.ofRat (B : Rat) :=
    (CReal.ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr hBpos)
  split at habs_lt
  · exact ⟨by grind, habs_lt⟩
  · have hr0 : r ≤ 0 := by have := CReal.le_total 0 r; grind
    exact ⟨by grind, by grind⟩

#assert_std3 evalZPolyC_root_count_le_deg
#assert_std3 zPoly_sqfree_simple_roots
#assert_std3 qqbar_cauchy_bound_pow2_sound

end

end LeanQbe.T.Examples.Flint.Proofs
