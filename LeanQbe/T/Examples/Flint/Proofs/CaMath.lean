/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
public import LeanQbe.T.Examples.Flint.Proofs.QqbarMath
public import LeanQbe.T.Examples.Flint.Proofs.MatrixCharpolyMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Mathematical Soundness Library for Calcium (`Flint/Proofs/CaMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) mathematical foundations powering all `107` Calcium WP proofs:
1. **Quarter-Separated `qqbar` Deduplication (`QqbarQuarterSep`)**: proves that two overlapping
   quarter-separated `qqbar` enclosures of the same polynomial MUST enclose the exact same complex
   root (`qqbarQuarterSep_eq_of_overlaps`), plus exact constructors for point balls (`i`) and
   `√d`.
2. **Universal Complex Krawczyk / Interval Newton Refinement (`caQqbarRefine_step_contains`)**:
   proves that every iteration of `ca_qqbar_refine_acb` preserves root membership for ALL `AcbVal`
   inputs (finite or indeterminate) using `QqbarMath.any_deriv_encl_contains_divDiff`.
3. **Closed-Form Vieta Complete-Homogeneous Ideal Theorem (`vieta_complete_homog_vanishes`)**:
   proves that all `n` monic triangular divided-difference generators
   `g_k = ∑_{j=0}^{k+1} q_{n-k-1+j} h_j(y_k, ..., y_{n-1})` built by `ca_field_build_ideal_vieta`
   vanish identically at scaled distinct roots `(D λ_0, ..., D λ_{n-1})`, establishing
   `CaFieldRef.Valid` for `hilbert_matrix.c`.
4. **Multivariate Remapping & Univariate Embedding Preservation**: `evalMpolyC_remap`,
   `evalMpolyC_fromZPolyVar`, `evalMpolyC_const`, `evalMpolyC_single_var`, and
   `caComplexSqrt` denesting/conjugate/ratio identities (`huge_expr.c`, `binet.c`).
5. **Parametric Transcendental Identities (`CaTransLaws`)**: minimal textbook real-analysis laws
   over `Ref/Real.lean` deriving exact complex `exp`, `sin`, `cos`, `log`, `atan`, `atanh`,
   roots of unity (`q ∈ {1,2,3,4,6,8,12}` & general), and the certified log-product zero test
   `caCheckLogLincomb_sound` (`elementary.c`, `machin.c`, `dft.c`).
6. **Exact `CaPoly` & `CaMat` Complex Algebra**: polynomial evaluation, normalization, schoolbook
   multiplication, balanced product tree (`ca_poly_set_roots` for `swinnerton_dyer_poly.c`),
   Horner evaluation, matrix multiplication/trace/Hilbert/DFT (`DFT⁻¹ · DFT = I_N`), and
   Faddeev–LeVerrier characteristic polynomial exactness over `CComplex`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

public section

/-! ## 1. Basic `CReal` / `CComplex` & `AcbVal` Helpers -/

theorem cReal_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hleQ : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    have hneQ : p ≠ q := fun h => hne (congrArg CReal.ofRat h)
    grind
  · intro hlt
    refine ⟨(CReal.ofRat_le_iff p q).mpr (by grind), fun h => ?_⟩
    have := (CReal.ofRat_inj (p := p) (q := q)).mp h
    grind

theorem cComplex_cAdd_eq (a b : CComplex) : CComplex.cAdd a b = a + b := rfl
theorem cComplex_cSub_eq (a b : CComplex) : CComplex.cSub a b = a - b := rfl
theorem cComplex_cMul_eq (a b : CComplex) : CComplex.cMul a b = a * b := rfl

theorem cMul_one_pair (z : CComplex) : CComplex.cMul z (1, 0) = z := CComplex.cMul_one z
theorem one_cMul_pair (z : CComplex) : CComplex.cMul (1, 0) z = z := CComplex.one_cMul z

theorem cComplex_mul_cInv_self {z : CComplex} (hz : z ≠ (0, 0)) :
    CComplex.cMul z (caComplexInv z) = (1, 0) := by
  have hnsq : z.1 * z.1 + z.2 * z.2 ≠ 0 := by
    intro h0
    have h1 := CReal.sq_nonneg z.1
    have h2 := CReal.sq_nonneg z.2
    have hz1 : z.1 * z.1 = 0 := by grind
    have hz2 : z.2 * z.2 = 0 := by grind
    exact hz (CComplex.ext (by grind) (by grind))
  unfold caComplexInv CComplex.cMul; dsimp only
  apply CComplex.ext <;> dsimp only
  · have h := CReal.mul_inv_cancel hnsq; grind
  · grind

theorem cComplex_cInv_mul_self {z : CComplex} (hz : z ≠ (0, 0)) :
    CComplex.cMul (caComplexInv z) z = (1, 0) := by
  rw [CComplex.cMul_comm]; exact cComplex_mul_cInv_self hz

theorem cComplex_cDiv_mul_cancel {z w : CComplex} (hw : w ≠ (0, 0)) :
    CComplex.cMul (caComplexDiv z w) w = z := by
  unfold caComplexDiv
  rw [CComplex.cMul_assoc, cComplex_cInv_mul_self hw, cMul_one_pair]

theorem cComplex_cDiv_eq_iff {z w q : CComplex} (hw : w ≠ (0, 0)) :
    caComplexDiv z w = q ↔ z = CComplex.cMul q w := by
  constructor
  · intro h; subst h; exact (cComplex_cDiv_mul_cancel hw).symm
  · intro h; subst h; unfold caComplexDiv
    rw [CComplex.cMul_assoc, cComplex_mul_cInv_self hw, cMul_one_pair]

theorem cComplex_cDiv_zero_left (w : CComplex) : caComplexDiv (0, 0) w = (0, 0) := by
  unfold caComplexDiv; exact CComplex.zero_cMul _

theorem cComplex_cDiv_one (z : CComplex) : caComplexDiv z (1, 0) = z := by
  have h1 : ((1 : CReal), (0 : CReal)) ≠ (0, 0) := CComplex.zero_ne_one.symm
  rw [cComplex_cDiv_eq_iff h1]
  exact (cMul_one_pair z).symm

theorem cComplex_cMul_cDiv_cMul {a b c d : CComplex} (hb : b ≠ (0, 0)) (hd : d ≠ (0, 0)) :
    CComplex.cMul (caComplexDiv a b) (caComplexDiv c d) =
      caComplexDiv (CComplex.cMul a c) (CComplex.cMul b d) := by
  have hbd : CComplex.cMul b d ≠ (0, 0) := fun h => by
    rcases CComplex.cMul_eq_zero_iff.mp h with h1 | h2
    · exact hb h1
    · exact hd h2
  rw [eq_comm, cComplex_cDiv_eq_iff hbd]
  calc
    CComplex.cMul a c = CComplex.cMul (CComplex.cMul (caComplexDiv a b) b)
        (CComplex.cMul (caComplexDiv c d) d) := by
      rw [cComplex_cDiv_mul_cancel hb, cComplex_cDiv_mul_cancel hd]
    _ = CComplex.cMul (CComplex.cMul (caComplexDiv a b) (caComplexDiv c d))
        (CComplex.cMul b d) := by
      change (caComplexDiv a b * b) * (caComplexDiv c d * d) =
        (caComplexDiv a b * caComplexDiv c d) * (b * d)
      grind

theorem cComplex_cDiv_add_cDiv {a b c d : CComplex} (hb : b ≠ (0, 0)) (hd : d ≠ (0, 0)) :
    CComplex.cAdd (caComplexDiv a b) (caComplexDiv c d) =
      caComplexDiv (CComplex.cAdd (CComplex.cMul a d) (CComplex.cMul c b)) (CComplex.cMul b d) := by
  have hbd : CComplex.cMul b d ≠ (0, 0) := fun h => by
    rcases CComplex.cMul_eq_zero_iff.mp h with h1 | h2
    · exact hb h1
    · exact hd h2
  rw [eq_comm, cComplex_cDiv_eq_iff hbd]
  change a * d + c * b = (caComplexDiv a b + caComplexDiv c d) * (b * d)
  have h1 : caComplexDiv a b * b = a := cComplex_cDiv_mul_cancel hb
  have h2 : caComplexDiv c d * d = c := cComplex_cDiv_mul_cancel hd
  calc
    a * d + c * b = (caComplexDiv a b * b) * d + (caComplexDiv c d * d) * b := by rw [h1, h2]
    _ = (caComplexDiv a b + caComplexDiv c d) * (b * d) := by grind

theorem cComplex_cDiv_sub_cDiv {a b c d : CComplex} (hb : b ≠ (0, 0)) (hd : d ≠ (0, 0)) :
    CComplex.cSub (caComplexDiv a b) (caComplexDiv c d) =
      caComplexDiv (CComplex.cSub (CComplex.cMul a d) (CComplex.cMul c b)) (CComplex.cMul b d) := by
  have hbd : CComplex.cMul b d ≠ (0, 0) := fun h => by
    rcases CComplex.cMul_eq_zero_iff.mp h with h1 | h2
    · exact hb h1
    · exact hd h2
  rw [eq_comm, cComplex_cDiv_eq_iff hbd]
  change a * d - c * b = (caComplexDiv a b - caComplexDiv c d) * (b * d)
  have h1 : caComplexDiv a b * b = a := cComplex_cDiv_mul_cancel hb
  have h2 : caComplexDiv c d * d = c := cComplex_cDiv_mul_cancel hd
  calc
    a * d - c * b = (caComplexDiv a b * b) * d - (caComplexDiv c d * d) * b := by rw [h1, h2]
    _ = (caComplexDiv a b - caComplexDiv c d) * (b * d) := by grind

theorem cComplex_cDiv_cancel_right {a b g : CComplex} (hb : b ≠ (0, 0)) (hg : g ≠ (0, 0)) :
    caComplexDiv (CComplex.cMul a g) (CComplex.cMul b g) = caComplexDiv a b := by
  have hbg : CComplex.cMul b g ≠ (0, 0) := fun h => by
    rcases CComplex.cMul_eq_zero_iff.mp h with h1 | h2
    · exact hb h1
    · exact hg h2
  rw [cComplex_cDiv_eq_iff hbg]
  change a * g = caComplexDiv a b * (b * g)
  have h1 : caComplexDiv a b * b = a := cComplex_cDiv_mul_cancel hb
  calc
    a * g = (caComplexDiv a b * b) * g := by rw [h1]
    _ = caComplexDiv a b * (b * g) := by grind

theorem zero_cMul_pair (z : CComplex) : CComplex.cMul (0, 0) z = (0, 0) := CComplex.zero_cMul z
theorem zero_cAdd_pair (z : CComplex) : CComplex.cAdd (0, 0) z = z := CComplex.zero_cAdd z
theorem cAdd_zero_pair (z : CComplex) : CComplex.cAdd z (0, 0) = z := CComplex.cAdd_zero z

theorem cReal_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b :=
  ⟨CReal.mul_nonneg ha.1 hb.1, fun h0 => by
    have ha0 : a ≠ 0 := ha.2.symm
    have hb0 : b ≠ 0 := hb.2.symm
    have : a * b = 0 := h0.symm
    grind⟩

theorem cComplex_cInv_cDiv {a b : CComplex} (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0)) :
    caComplexInv (caComplexDiv a b) = caComplexDiv b a := by
  have hne : caComplexDiv a b ≠ (0, 0) := fun h => by
    have hc := cComplex_cDiv_mul_cancel (z := a) hb
    rw [h, zero_cMul_pair] at hc
    exact ha hc.symm
  have hprod : CComplex.cMul (caComplexDiv b a) (caComplexDiv a b) = (1, 0) := by
    rw [cComplex_cMul_cDiv_cMul ha hb, CComplex.cMul_comm b a]
    rw [cComplex_cDiv_eq_iff (fun h => by
      rcases CComplex.cMul_eq_zero_iff.mp h with h1 | h2
      · exact ha h1
      · exact hb h2)]
    exact (one_cMul_pair _).symm
  have h := CComplex.cMul_assoc (caComplexDiv b a) (caComplexDiv a b)
    (caComplexInv (caComplexDiv a b))
  rw [hprod, one_cMul_pair, cComplex_mul_cInv_self hne, cMul_one_pair] at h
  exact h

theorem caComplexPow_add (z : CComplex) (m n : Nat) :
    caComplexPow z (m + n) = CComplex.cMul (caComplexPow z m) (caComplexPow z n) := by
  induction n with
  | zero => simp [caComplexPow]; exact (CComplex.cMul_one _).symm
  | succ k ih =>
    rw [Nat.add_succ, caComplexPow, caComplexPow, ih]
    exact CComplex.cMul_assoc _ _ _

theorem caComplexPow_mul_base (z w : CComplex) (n : Nat) :
    caComplexPow (CComplex.cMul z w) n = CComplex.cMul (caComplexPow z n) (caComplexPow w n) := by
  induction n with
  | zero => simp [caComplexPow]; exact (CComplex.one_cMul _).symm
  | succ k ih =>
    simp only [caComplexPow, ih]
    change (caComplexPow z k * caComplexPow w k) * (z * w) =
      (caComplexPow z k * z) * (caComplexPow w k * w)
    grind

theorem caComplexPow_ne_zero {z : CComplex} (hz : z ≠ (0, 0)) (n : Nat) :
    caComplexPow z n ≠ (0, 0) := by
  induction n with
  | zero => exact CComplex.zero_ne_one.symm
  | succ k ih =>
    intro h0
    rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
    · exact ih h1
    · exact hz h2

/-- Signed integer power `z^e` on `CComplex` (`0^{-k} = 0`). -/
@[expose] public noncomputable def caComplexZPow (z : CComplex) (e : Int) : CComplex :=
  if 0 ≤ e then caComplexPow z e.toNat else caComplexInv (caComplexPow z (-e).toNat)

theorem caComplexZPow_nat (z : CComplex) (n : Nat) :
    caComplexZPow z (n : Int) = caComplexPow z n := by
  unfold caComplexZPow
  have h0 : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  simp only [h0, ↓reduceIte, Int.toNat_natCast]

theorem caComplexZPow_neg {z : CComplex} (hz : z ≠ (0, 0)) (e : Int) :
    caComplexZPow z (-e) = caComplexInv (caComplexZPow z e) := by
  unfold caComplexZPow
  by_cases h0 : (0 : Int) ≤ e
  · by_cases he0 : e = 0
    · subst he0; simp [caComplexPow]; rw [caComplexInv_eq]
      unfold CComplex.cInv CComplex.normSq
      apply CComplex.ext <;> dsimp only <;> grind
    · have hneg : ¬ (0 : Int) ≤ -e := by omega
      have hpos : (0 : Int) ≤ -(-e) := by omega
      simp only [h0, hneg, ↓reduceIte, Int.neg_neg]
  · have hpos : (0 : Int) ≤ -e := by omega
    simp only [h0, hpos, ↓reduceIte]
    have hpnz : caComplexPow z (-e).toNat ≠ (0, 0) := caComplexPow_ne_zero hz _
    have hinv_inv : ∀ w : CComplex, w ≠ (0, 0) → caComplexInv (caComplexInv w) = w := fun w hw => by
      have h1 : ((1 : CReal), (0 : CReal)) ≠ (0, 0) := CComplex.zero_ne_one.symm
      have h := cComplex_cInv_cDiv h1 hw
      rw [cComplex_cDiv_one] at h
      have h2 : caComplexDiv (1, 0) w = caComplexInv w := by
        unfold caComplexDiv; exact one_cMul_pair _
      rw [h2] at h; exact h
    exact (hinv_inv _ hpnz).symm

theorem caComplexZPow_add {z : CComplex} (hz : z ≠ (0, 0)) (a b : Int) :
    caComplexZPow z (a + b) = CComplex.cMul (caComplexZPow z a) (caComplexZPow z b) := by
  have hsub_nat : ∀ m n : Nat,
      caComplexZPow z ((m : Int) - (n : Int)) =
        CComplex.cMul (caComplexPow z m) (caComplexInv (caComplexPow z n)) := fun m n => by
    by_cases hle : n ≤ m
    · have hnn : (0 : Int) ≤ (m : Int) - (n : Int) := by omega
      have hto : ((m : Int) - (n : Int)).toNat = m - n := by omega
      unfold caComplexZPow; simp only [hnn, ↓reduceIte, hto]
      have hmn : m - n + n = m := by omega
      have hp := caComplexPow_add z (m - n) n
      rw [hmn] at hp
      have hnz := caComplexPow_ne_zero hz n
      rw [hp, CComplex.cMul_assoc, cComplex_mul_cInv_self hnz, cMul_one_pair]
    · have hlt : ¬ (0 : Int) ≤ (m : Int) - (n : Int) := by omega
      have hto : (-((m : Int) - (n : Int))).toNat = n - m := by omega
      unfold caComplexZPow; simp only [hlt, ↓reduceIte, hto]
      have hnm : m + (n - m) = n := by omega
      have hp := caComplexPow_add z m (n - m)
      rw [hnm] at hp
      have hnz2 := caComplexPow_ne_zero hz (n - m)
      have hnz3 := caComplexPow_ne_zero hz n
      have hmul : CComplex.cMul (caComplexInv (caComplexPow z (n - m))) (caComplexPow z n) =
          caComplexPow z m := by
        rw [hp, CComplex.cMul_comm (caComplexPow z m), ← CComplex.cMul_assoc,
          cComplex_cInv_mul_self hnz2, one_cMul_pair]
      have h2 := congrArg (fun u => CComplex.cMul u (caComplexInv (caComplexPow z n))) hmul
      rw [CComplex.cMul_assoc, cComplex_mul_cInv_self hnz3, cMul_one_pair] at h2
      exact h2
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hae : a = (a.toNat : Int) := by omega
    have hbe : b = (b.toNat : Int) := by omega
    rw [hae, hbe, ← Int.natCast_add, caComplexZPow_nat, caComplexZPow_nat, caComplexZPow_nat]
    exact caComplexPow_add z a.toNat b.toNat
  · have hae : a = (a.toNat : Int) := by omega
    have hbe : b = -((-b).toNat : Int) := by omega
    rw [hae, hbe, show (a.toNat : Int) + -((-b).toNat : Int) = (a.toNat : Int) - ((-b).toNat : Int)
      by omega, hsub_nat, caComplexZPow_nat, caComplexZPow_neg hz, caComplexZPow_nat]
  · have hae : a = -((-a).toNat : Int) := by omega
    have hbe : b = (b.toNat : Int) := by omega
    rw [hae, hbe, show -((-a).toNat : Int) + (b.toNat : Int) = (b.toNat : Int) - ((-a).toNat : Int)
      by omega, hsub_nat, caComplexZPow_neg hz, caComplexZPow_nat, caComplexZPow_nat,
      CComplex.cMul_comm]
  · have hae : a = -((-a).toNat : Int) := by omega
    have hbe : b = -((-b).toNat : Int) := by omega
    rw [hae, hbe, show -((-a).toNat : Int) + -((-b).toNat : Int) =
      -((((-a).toNat + (-b).toNat : Nat) : Int)) by omega]
    rw [caComplexZPow_neg hz, caComplexZPow_neg hz, caComplexZPow_neg hz,
      caComplexZPow_nat, caComplexZPow_nat, caComplexZPow_nat, caComplexPow_add]
    have hnz1 := caComplexPow_ne_zero hz (-a).toNat
    have hnz2 := caComplexPow_ne_zero hz (-b).toNat
    have h1 := cComplex_cMul_cDiv_cMul hnz1 hnz2 (a := (1, 0)) (c := (1, 0))
    have hinv : ∀ w, caComplexDiv (1, 0) w = caComplexInv w := fun w => by
      unfold caComplexDiv; exact one_cMul_pair _
    rw [hinv, hinv, one_cMul_pair, hinv] at h1
    exact h1.symm

/-! ## 2. Quarter-Separated `qqbar` Deduplication (`QqbarQuarterSep`) -/

/-- Clean explicit `|a - b|` via `CReal` inequalities (avoids `Abs` instance assumptions). -/
@[expose] public def cRealDistGt (d x y : CReal) : Prop :=
  d < x - y ∨ d < y - x

/-- Clean `QqbarQuarterSep` using `cRealDistGt`: `b` is a finite box enclosing `z` whose `L∞`
radius `R = max(br.rad, bi.rad)` satisfies `4 R < max(|z.1 - w.1|, |z.2 - w.2|)` for every other
root `w ≠ z` of `P`. -/
@[expose] public def QqbarQSep (P : FmpzPoly) (z : CComplex) (b : AcbVal) : Prop :=
  ∃ br bi : RatBall,
    b = (.ball br, .ball bi) ∧
    b.contains z ∧
    ∀ w : CComplex, evalZPolyC P w = (0, 0) → w ≠ z →
      cRealDistGt (CReal.ofRat (4 * max br.rad bi.rad)) z.1 w.1 ∨
      cRealDistGt (CReal.ofRat (4 * max br.rad bi.rad)) z.2 w.2

/-- Two `ArbVal` balls overlap iff some real point belongs to both (or either is `.indet`). -/
@[expose] public def ArbVal.overlaps (a b : ArbVal) : Prop :=
  ∃ x : CReal, a.contains x ∧ b.contains x

/-- Two `AcbVal` boxes overlap iff some complex point belongs to both. -/
@[expose] public def AcbVal.overlaps (a b : AcbVal) : Prop :=
  ∃ u : CComplex, a.contains u ∧ b.contains u

private theorem cReal_dist_of_ball_overlap {b1 b2 : RatBall} {x1 x2 u : CReal}
    (h1 : CReal.inBall x1 b1) (h2 : CReal.inBall x2 b2)
    (hu1 : CReal.inBall u b1) (hu2 : CReal.inBall u b2) :
    ¬ cRealDistGt (CReal.ofRat (2 * b1.rad + 2 * b2.rad)) x1 x2 := by
  rcases h1 with ⟨h1l, h1u⟩
  rcases h2 with ⟨h2l, h2u⟩
  rcases hu1 with ⟨hu1l, hu1u⟩
  rcases hu2 with ⟨hu2l, hu2u⟩
  have heq : CReal.ofRat (2 * b1.rad + 2 * b2.rad) =
      (CReal.ofRat (b1.mid + b1.rad) - CReal.ofRat (b1.mid - b1.rad)) +
      (CReal.ofRat (b2.mid + b2.rad) - CReal.ofRat (b2.mid - b2.rad)) := by
    rw [← CReal.ofRat_sub, ← CReal.ofRat_sub, ← CReal.ofRat_add]; congr 1; grind
  rintro (hgt | hgt)
  · have hsum : x1 - x2 ≤ CReal.ofRat (2 * b1.rad + 2 * b2.rad) := by rw [heq]; grind
    exact absurd hgt (fun h => by grind)
  · have hsum : x2 - x1 ≤ CReal.ofRat (2 * b1.rad + 2 * b2.rad) := by rw [heq]; grind
    exact absurd hgt (fun h => by grind)

/-- **Overlap-Deduplication Uniqueness (`qqbarQSep_eq_of_overlaps`):**
if two quarter-separated enclosures `b1, b2` of roots `z1, z2` of the SAME polynomial `P` overlap,
then `z1 = z2`! Powers `ca_ctx_ext_find_or_add_qqbar`. -/
public theorem qqbarQSep_eq_of_overlaps {P : FmpzPoly} {z1 z2 : CComplex} {b1 b2 : AcbVal}
    (hp1 : evalZPolyC P z1 = (0, 0)) (hp2 : evalZPolyC P z2 = (0, 0))
    (hs1 : QqbarQSep P z1 b1) (hs2 : QqbarQSep P z2 b2)
    (hov : AcbVal.overlaps b1 b2) : z1 = z2 := by
  apply Classical.byContradiction; intro hne
  obtain ⟨br1, bi1, rfl, hz1, hsep1⟩ := hs1
  obtain ⟨br2, bi2, rfl, hz2, hsep2⟩ := hs2
  obtain ⟨u, hu1, hu2⟩ := hov
  let r1 := max br1.rad bi1.rad
  let r2 := max br2.rad bi2.rad
  have hr1_le : br1.rad ≤ r1 ∧ bi1.rad ≤ r1 := ⟨by grind, by grind⟩
  have hr2_le : br2.rad ≤ r2 ∧ bi2.rad ≤ r2 := ⟨by grind, by grind⟩
  have hnr := cReal_dist_of_ball_overlap hz1.1 hz2.1 hu1.1 hu2.1
  have hni := cReal_dist_of_ball_overlap hz1.2 hz2.2 hu1.2 hu2.2
  by_cases hle : r2 ≤ r1
  · have hleR : CReal.ofRat (2 * br1.rad + 2 * br2.rad) ≤ CReal.ofRat (4 * r1) :=
      (CReal.ofRat_le_iff _ _).mpr (by grind)
    have hleI : CReal.ofRat (2 * bi1.rad + 2 * bi2.rad) ≤ CReal.ofRat (4 * r1) :=
      (CReal.ofRat_le_iff _ _).mpr (by grind)
    rcases hsep1 z2 hp2 (fun h => hne h.symm) with (h | h) | (h | h)
    · exact hnr (Or.inl (by grind))
    · exact hnr (Or.inr (by grind))
    · exact hni (Or.inl (by grind))
    · exact hni (Or.inr (by grind))
  · have hleR : CReal.ofRat (2 * br1.rad + 2 * br2.rad) ≤ CReal.ofRat (4 * r2) :=
      (CReal.ofRat_le_iff _ _).mpr (by grind)
    have hleI : CReal.ofRat (2 * bi1.rad + 2 * bi2.rad) ≤ CReal.ofRat (4 * r2) :=
      (CReal.ofRat_le_iff _ _).mpr (by grind)
    rcases hsep2 z1 hp1 hne with (h | h) | (h | h)
    · exact hnr (Or.inr (by grind))
    · exact hnr (Or.inl (by grind))
    · exact hni (Or.inr (by grind))
    · exact hni (Or.inl (by grind))

/-- `QqbarQSep` implies unique root isolation (`QqbarRootUnique`). -/
public theorem qqbarQSep_unique {P : FmpzPoly} {z : CComplex} {b : AcbVal}
    (hs : QqbarQSep P z b) :
    ∀ w : CComplex, b.contains w → evalZPolyC P w = (0, 0) → w = z := by
  intro w hw hpw
  apply Classical.byContradiction; intro hne
  obtain ⟨br, bi, rfl, hz, hsep⟩ := hs
  have hnr := cReal_dist_of_ball_overlap (b1 := br) (b2 := br) hz.1 hw.1 hw.1 hw.1
  have hni := cReal_dist_of_ball_overlap (b1 := bi) (b2 := bi) hz.2 hw.2 hw.2 hw.2
  have hbr : br.rad ≤ max br.rad bi.rad := by grind
  have hbi : bi.rad ≤ max br.rad bi.rad := by grind
  have hleR : CReal.ofRat (2 * br.rad + 2 * br.rad) ≤ CReal.ofRat (4 * max br.rad bi.rad) :=
    (CReal.ofRat_le_iff _ _).mpr (by grind)
  have hleI : CReal.ofRat (2 * bi.rad + 2 * bi.rad) ≤ CReal.ofRat (4 * max br.rad bi.rad) :=
    (CReal.ofRat_le_iff _ _).mpr (by grind)
  rcases hsep w hpw hne with (h | h) | (h | h)
  · exact hnr (Or.inl (by grind))
  · exact hnr (Or.inr (by grind))
  · exact hni (Or.inl (by grind))
  · exact hni (Or.inr (by grind))

/-- Any exact rational point box `([q1 ± 0], [q2 ± 0])` satisfies `QqbarQSep` for any polynomial
`P` having `(q1, q2)` as a root (in particular, `ca_i`!). -/
public theorem qqbarQSep_of_point {P : FmpzPoly} (q1 q2 : Rat) :
    QqbarQSep P (CReal.ofRat q1, CReal.ofRat q2)
      (.ball (RatBall.point q1), .ball (RatBall.point q2)) := by
  refine ⟨RatBall.point q1, RatBall.point q2, rfl,
    ⟨ArbVal.contains_point q1, ArbVal.contains_point q2⟩, fun w _ hne => ?_⟩
  have h0 : 4 * max (RatBall.point q1).rad (RatBall.point q2).rad = 0 := by
    simp only [RatBall.point]; grind
  rw [h0, CReal.ofRat_zero]
  by_cases h1 : CReal.ofRat q1 = w.1
  · right
    have h2 : CReal.ofRat q2 ≠ w.2 := fun heq => hne (CComplex.ext h1.symm heq.symm)
    rcases CReal.le_total (CReal.ofRat q2) w.2 with hle | hge
    · exact Or.inr ⟨by grind, fun h => h2 (by grind)⟩
    · exact Or.inl ⟨by grind, fun h => h2 (by grind)⟩
  · left
    rcases CReal.le_total (CReal.ofRat q1) w.1 with hle | hge
    · exact Or.inr ⟨by grind, fun h => h1 (by grind)⟩
    · exact Or.inl ⟨by grind, fun h => h1 (by grind)⟩

/-- Positive-real root `+√d` (`d ≥ 1`) of `x^2 - d = 0` enclosed in `([m ± r], [0 ± 0])` with
`2 * r < 1` satisfies `QqbarQSep` (powers `ca_sqrt_squarefree_int`!). -/
public theorem qqbarQSep_sqrt_pos {d : Int} (hd : 1 ≤ d) {br : RatBall}
    (hmem : CReal.inBall (cSqrt (CReal.ofRat (d : Rat))) br)
    (hrad : 2 * br.rad < (1 : Rat)) :
    QqbarQSep [-d, 0, 1] (cSqrt (CReal.ofRat (d : Rat)), 0)
      (.ball br, .ball (RatBall.point 0)) := by
  refine ⟨br, RatBall.point 0, rfl, ⟨hmem, ArbVal.contains_point 0⟩, fun w hpw hne => ?_⟩
  have hnn : (0 : CReal) ≤ CReal.ofRat (d : Rat) := (CReal.ofRat_le_iff 0 _).mpr (by
    exact Rat.intCast_nonneg.mpr (by omega))
  have hs_ge1 : (1 : CReal) ≤ cSqrt (CReal.ofRat (d : Rat)) := by
    have hd1 : (1 : CReal) ≤ CReal.ofRat (d : Rat) :=
      (CReal.ofRat_le_iff 1 _).mpr (by simpa using Rat.intCast_le_intCast.mpr hd)
    have hsq : cSqrt (CReal.ofRat (d : Rat)) * cSqrt (CReal.ofRat (d : Rat)) =
        CReal.ofRat (d : Rat) := cSqrt_mul_self hnn
    rcases CReal.le_total 1 (cSqrt (CReal.ofRat (d : Rat))) with hle | hlt
    · exact hle
    · have h1 := CReal.mul_le_mul_of_nonneg_left hlt (cSqrt_nonneg (CReal.ofRat (d : Rat)))
      have h2 := CReal.mul_le_mul_of_nonneg_right hlt (by grind : (0 : CReal) ≤ 1)
      have : cSqrt (CReal.ofRat (d : Rat)) * cSqrt (CReal.ofRat (d : Rat)) ≤ 1 := by grind
      have heq : CReal.ofRat (d : Rat) = 1 := CReal.le_antisymm (by grind) hd1
      have : cSqrt (CReal.ofRat (d : Rat)) = 1 :=
        CReal.eq_of_sq_eq (cSqrt_nonneg _) (by grind) (by grind)
      grind
  have hroot : w * w = (CReal.ofRat (d : Rat), 0) := by
    simp only [evalZPolyC, Rat.intCast_neg, Rat.intCast_zero, Rat.intCast_one] at hpw
    have hre : -CReal.ofRat (d : Rat) + (w.1 * w.1 - w.2 * w.2) = 0 := by
      have := congrArg Prod.fst hpw
      dsimp only [CComplex.cAdd, CComplex.cMul] at this
      grind
    have him : w.1 * w.2 + w.2 * w.1 = 0 := by
      have := congrArg Prod.snd hpw
      dsimp only [CComplex.cAdd, CComplex.cMul] at this
      grind
    apply CComplex.ext
    · change w.1 * w.1 - w.2 * w.2 = CReal.ofRat (d : Rat); grind
    · change w.1 * w.2 + w.2 * w.1 = 0; exact him
  have hs_sq : (cSqrt (CReal.ofRat (d : Rat)), (0 : CReal)) *
      (cSqrt (CReal.ofRat (d : Rat)), (0 : CReal)) = (CReal.ofRat (d : Rat), 0) := by
    apply CComplex.ext
    · change cSqrt (CReal.ofRat (d : Rat)) * cSqrt (CReal.ofRat (d : Rat)) - 0 * 0 = _
      rw [cSqrt_mul_self hnn]; grind
    · change cSqrt (CReal.ofRat (d : Rat)) * 0 + 0 * cSqrt (CReal.ofRat (d : Rat)) = 0; grind
  have hfac : (w - (cSqrt (CReal.ofRat (d : Rat)), 0)) *
      (w + (cSqrt (CReal.ofRat (d : Rat)), 0)) = 0 := by
    have : (w - (cSqrt (CReal.ofRat (d : Rat)), 0)) *
        (w + (cSqrt (CReal.ofRat (d : Rat)), 0)) =
        w * w - (cSqrt (CReal.ofRat (d : Rat)), 0) * (cSqrt (CReal.ofRat (d : Rat)), 0) := by grind
    rw [this, hroot, hs_sq]; grind
  have hw_neg : w = (-cSqrt (CReal.ofRat (d : Rat)), 0) := by
    rcases CComplex.cMul_eq_zero_iff.mp hfac with h1 | h2
    · exfalso; apply hne
      apply CComplex.ext
      · have := congrArg Prod.fst h1; change w.1 - cSqrt (CReal.ofRat (d : Rat)) = 0 at this; grind
      · have := congrArg Prod.snd h1; change w.2 - 0 = 0 at this; grind
    · apply CComplex.ext
      · have := congrArg Prod.fst h2; change w.1 + cSqrt (CReal.ofRat (d : Rat)) = 0 at this; grind
      · have := congrArg Prod.snd h2; change w.2 + 0 = 0 at this; grind
  have hmax : max br.rad (RatBall.point 0).rad = br.rad := by
    have := br.rad_nonneg; simp [RatBall.point]; grind
  left; left
  rw [hmax, hw_neg]; dsimp only
  have h4 : CReal.ofRat (4 * br.rad) < CReal.ofRat 2 := (cReal_ofRat_lt_iff _ _).mpr (by grind)
  have h2 : CReal.ofRat 2 ≤ cSqrt (CReal.ofRat (d : Rat)) - -cSqrt (CReal.ofRat (d : Rat)) := by
    grind
  exact ⟨by grind, fun heq => by grind⟩

/-! ## 3. Universal Complex Krawczyk / Interval Newton Refinement (`ca_qqbar_refine_acb`) -/

/-- Zeroing the radius of any `ArbVal` (finite or `.indet`) leaves a common real point `m0`
belonging to BOTH the original ball and the zero-radius midpoint ball. -/
public theorem arbVal_zero_rad_common_point (v vMid : ArbVal) (mv : ArfVal) (rv : Option Rat)
    (hv : match v with
      | .ball b => mv = .finite b.mid ∧ rv = some b.rad
      | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none)
    (hvm : match vMid with
      | .ball b => mv = .finite b.mid ∧ some (0 : Rat) = some b.rad
      | .indet => (∀ q, mv ≠ .finite q) ∨ some (0 : Rat) = none)
    (fallback : CReal) :
    ∃ m0 : CReal, v.contains m0 ∧ vMid.contains m0 := by
  cases mv with
  | finite q =>
    refine ⟨CReal.ofRat q, ?_, ?_⟩
    · cases v with
      | indet => trivial
      | ball b =>
        rcases hv with ⟨h1, _⟩
        have hq : q = b.mid := by cases h1; rfl
        subst hq
        exact ⟨by have := b.rad_nonneg; grind, by have := b.rad_nonneg; grind⟩
    · cases vMid with
      | indet => trivial
      | ball b =>
        rcases hvm with ⟨h1, h2⟩
        have hq : q = b.mid := by cases h1; rfl
        have hr : (0 : Rat) = b.rad := Option.some.inj h2
        change CReal.ofRat (b.mid - b.rad) ≤ CReal.ofRat q ∧
          CReal.ofRat q ≤ CReal.ofRat (b.mid + b.rad)
        rw [← hq, ← hr]; exact ⟨by grind, by grind⟩
  | posInf =>
    refine ⟨fallback, ?_, ?_⟩
    · cases v with
      | indet => trivial
      | ball b => rcases hv with ⟨h1, _⟩; cases h1
    · cases vMid with
      | indet => trivial
      | ball b => rcases hvm with ⟨h1, _⟩; cases h1
  | negInf =>
    refine ⟨fallback, ?_, ?_⟩
    · cases v with
      | indet => trivial
      | ball b => rcases hv with ⟨h1, _⟩; cases h1
    · cases vMid with
      | indet => trivial
      | ball b => rcases hvm with ⟨h1, _⟩; cases h1
  | nan =>
    refine ⟨fallback, ?_, ?_⟩
    · cases v with
      | indet => trivial
      | ball b => rcases hv with ⟨h1, _⟩; cases h1
    · cases vMid with
      | indet => trivial
      | ball b => rcases hvm with ⟨h1, _⟩; cases h1

/-- **Universal Complex Interval-Newton Soundness (`caQqbarRefine_step_contains`):**
for ANY polynomial `P`, root `r` with `evalZPolyC P r = (0, 0)`, box `z ∋ r`, midpoint box `mid`,
`pm ∋ P(m0)`, `dpz` enclosing `P'(u)` for all `u ∈ z` with `0 ∉ dpz`, `step ∋ P(m0) / A`, and
`nxt ∋ m0 - step`, we have `nxt.contains r`! -/
public theorem caQqbarRefine_step_contains {P : FmpzPoly} {r m0 : CComplex}
    {z mid pm dpz step nxt : AcbVal}
    (hroot : evalZPolyC P r = (0, 0))
    (hz : z.contains r) (hmz : z.contains m0) (hmm : mid.contains m0)
    (hpm : pm.contains (evalZPolyC P m0))
    (hdpz : ∀ u : CComplex, z.contains u → dpz.contains (evalZPolyC (zPolyDeriv P) u))
    (hdpz0 : ¬ dpz.contains (0, 0))
    (hstep : ∀ u v : CComplex, pm.contains u → dpz.contains v → v ≠ (0, 0) →
      step.contains (cComplexDiv u v))
    (hnxt : ∀ u v : CComplex, mid.contains u → step.contains v →
      nxt.contains (CComplex.cSub u v)) :
    nxt.contains r := by
  have hdpz' : ∀ u : CComplex, z.contains u →
      dpz.contains (evalZPolyComplex (zPolyDeriv P) u) := fun u hu => by
    rw [← evalZPolyC_eq]; exact hdpz u hu
  have hdd_mem : dpz.contains (polyDivDiff P m0 r) :=
    any_deriv_encl_contains_divDiff P hmz hz hdpz'
  have hdd_ne : polyDivDiff P m0 r ≠ (0, 0) := fun h0 => hdpz0 (h0 ▸ hdd_mem)
  have hdiff := evalZPolyComplex_sub_eq_mul_divDiff P m0 r
  rw [← evalZPolyC_eq, ← evalZPolyC_eq, hroot] at hdiff
  have hpm_eq : evalZPolyC P m0 = (m0 - r) * polyDivDiff P m0 r := by
    have : evalZPolyC P m0 - (0, 0) = evalZPolyC P m0 := by
      change evalZPolyC P m0 - (0 : CComplex) = evalZPolyC P m0; grind
    rw [← this]; exact hdiff
  have hdiv_eq : cComplexDiv (evalZPolyC P m0) (polyDivDiff P m0 r) = m0 - r := by
    have hc : cComplexDiv (evalZPolyC P m0) (polyDivDiff P m0 r) =
        caComplexDiv (evalZPolyC P m0) (polyDivDiff P m0 r) := by
      unfold cComplexDiv caComplexDiv cComplexInv caComplexInv
      simp only [CReal.div_eq_mul_inv]
    rw [hc, cComplex_cDiv_eq_iff hdd_ne]
    exact hpm_eq
  have hst : step.contains (m0 - r) := hdiv_eq ▸ hstep _ _ hpm hdd_mem hdd_ne
  have hsub : CComplex.cSub m0 (m0 - r) = r := by change m0 - (m0 - r) = r; grind
  exact hsub ▸ hnxt m0 (m0 - r) hmm hst

/-! ## 4. Closed-Form Monic Vieta Complete-Homogeneous Ideal (`ca_field_build_ideal_vieta`) -/

/-- Exact complete homogeneous symmetric polynomial `h_j(y_k, ..., y_{n-1})` evaluated on `y`,
matching `h_arr[j]` at step `k` of `ca_field_build_ideal_vieta` verbatim! -/
@[expose] public def completeHomogEval (y : Nat → CComplex) (n : Nat) : Nat → Nat → CComplex
  | 0, 0 => (1, 0)
  | 0, _ + 1 => (0, 0)
  | _ + 1, 0 => (1, 0)
  | m + 1, j + 1 =>
    completeHomogEval y n m (j + 1) + y (n - 1 - m) * completeHomogEval y n (m + 1) j

/-- Coefficient of `u^d` in `E_k(u) = ∏_{r=0}^{k-1} (1 - y_r u)`. -/
@[expose] public def prodLinCoeff (y : Nat → CComplex) : Nat → Nat → CComplex
  | 0, 0 => (1, 0)
  | 0, _ + 1 => (0, 0)
  | _ + 1, 0 => (1, 0)
  | k + 1, d + 1 => prodLinCoeff y k (d + 1) - y k * prodLinCoeff y k d

theorem prodLinCoeff_eq_zero_of_gt (y : Nat → CComplex) :
    ∀ k d : Nat, k < d → prodLinCoeff y k d = (0, 0)
  | 0, d + 1, _ => rfl
  | k + 1, d + 1, hlt => by
    simp only [prodLinCoeff]
    rw [prodLinCoeff_eq_zero_of_gt y k (d + 1) (by omega),
        prodLinCoeff_eq_zero_of_gt y k d (by omega)]
    change (0 : CComplex) - y k * 0 = 0; grind

/-- **Complete-Homogeneous Vieta Recurrence Identity:**
if `q_{n-d} = prodLinCoeff y n d` for all `d ≤ n`
(i.e. `Q(t) = ∑_{i=0}^n q_i t^i = ∏_{r<n}(t - y_r)`),
then at step `m` (`0 ≤ m ≤ n`, corresponding to `k = n - m` remaining variables):
`∑_{j=0}^d q_{n - d + j} * h_j(y_{n-m}, ..., y_{n-1}) = prodLinCoeff y (n - m) d`!
Setting `d = (n - m) + 1` gives `g_{n - m} = 0`! -/
public theorem vieta_complete_homog_identity (y : Nat → CComplex) (q : Nat → CComplex) (n : Nat)
    (hq : ∀ d, d ≤ n → q (n - d) = prodLinCoeff y n d) :
    ∀ m, m ≤ n → ∀ d, d ≤ n →
      cSum (fun j => q (n - d + j) * completeHomogEval y n m j) (d + 1) =
        prodLinCoeff y (n - m) d := by
  intro m
  induction m with
  | zero =>
    intro _ d hd
    rw [Nat.sub_zero, cSum_single _ (idx := 0) (Nat.succ_pos d)]
    · simp only [Nat.add_zero, completeHomogEval]
      rw [hq d hd]; change prodLinCoeff y n d * 1 = _; grind
    · intro j _ hne
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => simp only [completeHomogEval]; change _ * 0 = 0; grind
  | succ m' ih =>
    intro hm d
    induction d with
    | zero =>
      intro _
      simp only [cSum, Nat.sub_zero, Nat.add_zero, completeHomogEval]
      have hqn : q n = (1, 0) := by
        have h0 := hq 0 (Nat.zero_le n); rw [Nat.sub_zero] at h0
        have hp0 : ∀ k, prodLinCoeff y k 0 = (1, 0) := fun k => by cases k <;> rfl
        rw [hp0] at h0; exact h0
      have hp0 : prodLinCoeff y (n - (m' + 1)) 0 = (1, 0) := by
        cases n - (m' + 1) <;> rfl
      rw [hqn, hp0]; change (0 : CComplex) + 1 * 1 = 1; grind
    | succ d' ihd =>
      intro hd
      have hih_m := ih (by omega) (d' + 1) hd
      have hih_d := ihd (by omega)
      have hkm : n - m' = (n - (m' + 1)) + 1 := by omega
      have hstep : prodLinCoeff y (n - m') (d' + 1) =
          prodLinCoeff y (n - (m' + 1)) (d' + 1) -
          y (n - 1 - m') * prodLinCoeff y (n - (m' + 1)) d' := by
        rw [hkm]; simp only [prodLinCoeff]
        have heq : n - (m' + 1) = n - 1 - m' := by omega
        rw [heq]
      -- Split `j = 0` from `j = 1..d'+1` using `h_{j+1}^{(m'+1)} = h_{j+1}^{(m')} + y h_j^{(m'+1)}`
      have hshift : ∀ (f : Nat → CComplex) (k : Nat),
          cSum f (k + 1) = f 0 + cSum (fun j => f (j + 1)) k := fun f k => by
        induction k with
        | zero => simp only [cSum]; change (0 : CComplex) + f 0 = f 0 + 0; grind
        | succ t iht =>
          change cSum f (t + 1) + f (t + 1) = f 0 + (cSum (fun j => f (j + 1)) t + f (t + 1))
          rw [iht]; grind
      have hL : cSum (fun j => q (n - (d' + 1) + j) * completeHomogEval y n (m' + 1) j) (d' + 2) =
          cSum (fun j => q (n - (d' + 1) + j) * completeHomogEval y n m' j) (d' + 2) +
          y (n - 1 - m') *
            cSum (fun j => q (n - d' + j) * completeHomogEval y n (m' + 1) j) (d' + 1) := by
        rw [hshift _ (d' + 1), hshift (fun j => q (n - (d' + 1) + j) *
            completeHomogEval y n m' j) (d' + 1)]
        have h0eq : completeHomogEval y n (m' + 1) 0 = completeHomogEval y n m' 0 := by
          cases m' <;> simp [completeHomogEval]
        rw [h0eq, cSum_mul_left]
        have hadd_sum :
            cSum (fun j => q (n - (d' + 1) + (j + 1)) * completeHomogEval y n m' (j + 1)) (d' + 1) +
            cSum (fun j => y (n - 1 - m') *
              (q (n - d' + j) * completeHomogEval y n (m' + 1) j)) (d' + 1) =
            cSum (fun j => q (n - (d' + 1) + (j + 1)) * completeHomogEval y n m' (j + 1) +
              y (n - 1 - m') * (q (n - d' + j) * completeHomogEval y n (m' + 1) j)) (d' + 1) :=
          (cSum_add _ _ (d' + 1)).symm
        have hcon : cSum (fun j => q (n - (d' + 1) + (j + 1)) *
              completeHomogEval y n (m' + 1) (j + 1)) (d' + 1) =
            cSum (fun j => q (n - (d' + 1) + (j + 1)) * completeHomogEval y n m' (j + 1) +
              y (n - 1 - m') * (q (n - d' + j) * completeHomogEval y n (m' + 1) j)) (d' + 1) := by
          apply cSum_congr; intro j _
          have hidx : n - (d' + 1) + (j + 1) = n - d' + j := by omega
          simp only [completeHomogEval, hidx]; grind
        rw [hcon, ← hadd_sum]; grind
      rw [hL, hih_m, hih_d, hstep]; grind

/-- **Main Vieta Generator Vanishing Corollary (`vieta_complete_homog_vanishes`):**
every generator `g_k` (`0 ≤ k < n`) built by `ca_field_build_ideal_vieta` vanishes at `y`! -/
public theorem vieta_complete_homog_vanishes (y : Nat → CComplex) (q : Nat → CComplex) (n : Nat)
    (hq : ∀ d, d ≤ n → q (n - d) = prodLinCoeff y n d)
    {k : Nat} (hk : k < n) :
    cSum (fun j => q (n - (k + 1) + j) * completeHomogEval y n (n - k) j) (k + 2) = (0, 0) := by
  have hid := vieta_complete_homog_identity y q n hq (n - k) (by omega) (k + 1) (by omega)
  have hsub : n - (n - k) = k := by omega
  rw [hsub] at hid
  rw [hid]
  exact prodLinCoeff_eq_zero_of_gt y k (k + 1) (by omega)

/-- Link `prodLinCoeff` to monic polynomial evaluation `Q(t) = ∏_{r < n} (t - y_r)` via
scaled rational polynomial `cp(x) = ∑ a_j x^j / D` with `n` distinct real roots `rs`. -/
public theorem prodLinCoeff_eq_scaled_vieta (p : FmpqPoly) (rs : List CReal) (D : Int)
    (hdistinct : ∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length),
      i < j → rs[i]'hi ≠ rs[j]'hj)
    (hlen : p.length = rs.length + 1)
    (hmonic : polyLastD p 0 = 1)
    (hroots : ∀ r ∈ rs, evalQPolyReal p r = 0)
    (d : Nat) (hd : d ≤ rs.length) :
    let y : Nat → CComplex := fun i => CComplex.ofRat (D : Rat) * CComplex.ofReal (rs.getD i 0)
    CComplex.ofRat ((D : Rat) ^ d * p.getD (rs.length - d) 0) = prodLinCoeff y rs.length d := by
  intro y
  have hv := vieta_elemSym p rs hdistinct hlen hmonic hroots hd
  have haux : ∀ (n : Nat) (l : List CReal), l.length = n → ∀ (k : Nat),
      prodLinCoeff (fun i => CComplex.ofRat (D : Rat) * CComplex.ofReal (l.getD i 0)) l.length k =
        CComplex.ofReal (CReal.pow (-CReal.ofRat (D : Rat)) k * elemSymReal k l) := by
    intro n
    induction n with
    | zero =>
      intro l hl k
      cases l with
      | nil =>
        cases k with
        | zero =>
          simp only [List.length_nil, prodLinCoeff, elemSymReal, CReal.pow, CReal.one_mul]; rfl
        | succ k' =>
          simp only [List.length_nil, prodLinCoeff, elemSymReal, CReal.mul_zero]; rfl
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl k
      have hne : l ≠ [] := by intro h; subst h; simp at hl
      have hsplit : ∀ (ys : List CReal), ys ≠ [] →
          ∃ xs a, ys = xs ++ [a] ∧ xs.length + 1 = ys.length := by
        intro ys; induction ys with
        | nil => intro h; exact absurd rfl h
        | cons y yt ihy =>
          intro _
          cases yt with
          | nil => exact ⟨[], y, rfl, rfl⟩
          | cons y2 yt2 =>
            obtain ⟨xs', a', heq', hlen'⟩ := ihy (by simp)
            exact ⟨y :: xs', a', by simp [heq'], by simp [hlen']⟩
      obtain ⟨xs, a, hle, hxs_len1⟩ := hsplit l hne
      have hxs_len : xs.length = m := by omega
      rw [hle]
      have hlen_app : (xs ++ [a]).length = xs.length + 1 := by simp
      rw [hlen_app]
      have hcongr : ∀ rLen r, rLen ≤ xs.length →
          prodLinCoeff (fun i => CComplex.ofRat (D : Rat) *
            CComplex.ofReal ((xs ++ [a]).getD i 0)) rLen r =
          prodLinCoeff (fun i => CComplex.ofRat (D : Rat) *
            CComplex.ofReal (xs.getD i 0)) rLen r := by
        intro rLen
        induction rLen with
        | zero => intro r _; cases r <;> rfl
        | succ m' ihm =>
          intro r hm
          cases r with
          | zero => rfl
          | succ r' =>
            simp only [prodLinCoeff]
            rw [ihm (r' + 1) (by omega), ihm r' (by omega)]
            have hget : (xs ++ [a]).getD m' 0 = xs.getD m' 0 := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : m' < xs.length)]
            rw [hget]
      cases k with
      | zero =>
        simp only [prodLinCoeff, CReal.pow, CReal.one_mul]
        have he0 : ∀ l' : List CReal, elemSymReal 0 l' = 1 := fun l' => by
          cases l' <;> rfl
        rw [he0]; rfl
      | succ k' =>
        simp only [prodLinCoeff]
        rw [hcongr xs.length (k' + 1) (Nat.le_refl _), hcongr xs.length k' (Nat.le_refl _),
          ih xs hxs_len (k' + 1), ih xs hxs_len k']
        have hgetA : (xs ++ [a]).getD xs.length 0 = a := by
          simp [List.getD_eq_getElem?_getD]
        rw [hgetA]
        have helem : ∀ (l1 : List CReal) (t : Nat),
            elemSymReal (t + 1) (l1 ++ [a]) = elemSymReal (t + 1) l1 + a * elemSymReal t l1 := by
          intro l1
          induction l1 with
          | nil =>
            intro t; cases t with
            | zero => simp [elemSymReal]; grind
            | succ t' => simp [elemSymReal]; grind
          | cons b bs ihb =>
            intro t
            cases t with
            | zero =>
              have h0 : ∀ l' : List CReal, elemSymReal 0 l' = 1 := fun l' => by
                cases l' <;> rfl
              simp only [List.cons_append, elemSymReal, h0]; rw [ihb 0, h0]; grind
            | succ t' =>
              simp only [List.cons_append, elemSymReal, ihb (t' + 1), ihb t']; grind
        rw [helem xs k']
        apply CComplex.ext
        · change CReal.pow (-CReal.ofRat (D : Rat)) (k' + 1) * elemSymReal (k' + 1) xs -
            ((CReal.ofRat (D : Rat) * a - 0 * 0) * (CReal.pow (-CReal.ofRat (D : Rat)) k' *
              elemSymReal k' xs) - (CReal.ofRat (D : Rat) * 0 + 0 * a) * 0) =
            CReal.pow (-CReal.ofRat (D : Rat)) (k' + 1) *
              (elemSymReal (k' + 1) xs + a * elemSymReal k' xs)
          simp only [CReal.pow]; grind
        · change 0 - ((CReal.ofRat (D : Rat) * a - 0 * 0) * 0 +
            (CReal.ofRat (D : Rat) * 0 + 0 * a) *
              (CReal.pow (-CReal.ofRat (D : Rat)) k' * elemSymReal k' xs)) = 0; grind
  rw [haux rs.length rs rfl d]
  have hpow : ∀ t : Nat, CReal.pow (-CReal.ofRat (D : Rat)) t =
      CReal.ofRat ((D : Rat) ^ t) * CReal.pow (-1) t := fun t => by
    induction t with
    | zero => simp [CReal.pow]; grind
    | succ s ihs =>
      change (-CReal.ofRat (D : Rat)) * CReal.pow (-CReal.ofRat (D : Rat)) s =
        CReal.ofRat ((D : Rat) ^ (s + 1)) * ((-1 : CReal) * CReal.pow (-1) s)
      rw [ihs, Rat.pow_succ, CReal.ofRat_mul]; grind
  rw [hpow d, CReal.mul_assoc]
  have hsign : CReal.pow (-1) d * elemSymReal d rs = CReal.ofRat (p.getD (rs.length - d) 0) := by
    have hsq : ∀ t : Nat, CReal.pow (-1) t * CReal.pow (-1) t = 1 := fun t => by
      induction t with
      | zero => simp [CReal.pow]; exact CReal.one_mul 1
      | succ s ihs =>
        change ((-1 : CReal) * CReal.pow (-1) s) * ((-1 : CReal) * CReal.pow (-1) s) = 1
        grind
    rw [hv, ← CReal.mul_assoc, hsq d, CReal.one_mul]
  rw [hsign, ← CReal.ofRat_mul]
  rfl

/-! ## 5. Multivariate Remapping, Univariate Embedding, & `caComplexSqrt` Identities -/

/-- Monomial evaluation under injective variable remapping `map : Nat → Nat`. -/
public theorem evalMonomialCAux_remap {vSrc vDst : Nat → CComplex} {map : Nat → Nat}
    (es : List Nat)
    (hmap : ∀ i, i < es.length → vDst (map i) = vSrc i)
    (hinj : ∀ i j, i < es.length → j < es.length → map i = map j → i = j)
    (nvDst : Nat) (hlt : ∀ i, i < es.length → map i < nvDst) :
    let eDst : List Nat := List.ofFn fun idx : Fin nvDst =>
      (List.range es.length).foldl (fun acc i => if map i = idx.1 then es.getD i 0 else acc) 0
    evalMonomialCAux vDst 0 eDst = evalMonomialCAux vSrc 0 es := by
  intro eDst
  have hpow_prod : ∀ (v : Nat → CComplex) (idx : Nat) (l : List Nat),
      evalMonomialCAux v idx l =
        (List.range l.length).foldl
          (fun acc j => CComplex.cMul acc (caComplexPow (v (idx + j)) (l.getD j 0))) (1, 0) := by
    intro v idx l
    have hshift : ∀ (xs : List Nat) (a : CComplex) (f : Nat → CComplex),
        xs.foldl (fun acc j => CComplex.cMul acc (f j)) a =
          CComplex.cMul a (xs.foldl (fun acc j => CComplex.cMul acc (f j)) (1, 0)) := by
      intro xs; induction xs with
      | nil => intro a _; exact (cMul_one_pair a).symm
      | cons x xt ih =>
        intro a f; simp only [List.foldl_cons, one_cMul_pair]
        rw [ih (CComplex.cMul a (f x)), ih (f x), CComplex.cMul_assoc]
    induction l generalizing idx with
    | nil => rfl
    | cons e rest ih =>
      simp only [evalMonomialCAux, List.length_cons, List.range_succ_eq_map, List.foldl_cons,
        List.foldl_map, Nat.add_zero, List.getD_cons_zero, one_cMul_pair]
      rw [hshift (List.range rest.length) (caComplexPow (v idx) e)]
      congr 1
      rw [ih (idx + 1)]
      have hcon : ∀ (xs : List Nat) (a : CComplex),
          xs.foldl (fun acc j => CComplex.cMul acc (caComplexPow (v (idx + (j + 1)))
            ((e :: rest).getD (j + 1) 0))) a =
          xs.foldl (fun acc j => CComplex.cMul acc (caComplexPow (v (idx + 1 + j))
            (rest.getD j 0))) a := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x xt ihx =>
          intro a; simp only [List.foldl_cons, List.getD_cons_succ,
            show idx + (x + 1) = idx + 1 + x by omega]
          exact ihx _
      exact (hcon (List.range rest.length) (1, 0)).symm
  have hget : ∀ j : Nat, j < nvDst →
      eDst.getD j 0 =
        (List.range es.length).foldl (fun acc i => if map i = j then es.getD i 0 else acc) 0 := by
    intro j hj
    simp only [eDst, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, ↓reduceDIte,
      Option.getD_some]
  have hfold_hit : ∀ (k i : Nat), k ≤ es.length → i < k →
      (List.range k).foldl (fun acc r => if map r = map i then es.getD r 0 else acc) 0 =
        es.getD i 0 := by
    intro k
    induction k with
    | zero => intro _ _ hi; omega
    | succ t iht =>
      intro i ht hi
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hit : i = t
      · subst hit; simp
      · have hne : map t ≠ map i := fun h => hit (hinj t i (by omega) (by omega) h).symm
        simp only [hne, ↓reduceIte]
        exact iht i (by omega) (by omega)
  have hfold_miss : ∀ (k j : Nat), (∀ i, i < k → map i ≠ j) →
      (List.range k).foldl (fun acc r => if map r = j then es.getD r 0 else acc) 0 = 0 := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ t iht =>
      intro j hno
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hnt : map t ≠ j := hno t (Nat.lt_succ_self t)
      simp only [hnt, ↓reduceIte]
      exact iht j (fun i hi => hno i (by omega))
  let fDst : Nat → CComplex := fun j => caComplexPow (vDst j) (eDst.getD j 0)
  let fSrc : Nat → CComplex := fun i => caComplexPow (vSrc i) (es.getD i 0)
  let inImg : Nat → Nat → Bool := fun k j => (List.range k).any (fun i => decide (map i = j))
  have hinImg_iff : ∀ k j, inImg k j = true ↔ ∃ i, i < k ∧ map i = j := fun k j => by
    simp only [inImg, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  have hmain : ∀ k, k ≤ es.length →
      (List.range nvDst).foldl (fun acc j =>
        CComplex.cMul acc (if inImg k j then fDst j else (1, 0))) (1, 0) =
      (List.range k).foldl (fun acc i => CComplex.cMul acc (fSrc i)) (1, 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 : ∀ l : List Nat, l.foldl (fun acc j =>
          CComplex.cMul acc (if inImg 0 j then fDst j else (1, 0))) (1, 0) = (1, 0) := by
        intro l; induction l with
        | nil => rfl
        | cons x xt ihx =>
          have h0 : inImg 0 x = false := rfl
          simp only [List.foldl_cons, h0, Bool.false_eq_true, ↓reduceIte, one_cMul_pair]; exact ihx
      exact h1 (List.range nvDst)
    | succ t iht =>
      intro ht
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← iht (by omega)]
      have hmt_lt : map t < nvDst := hlt t (by omega)
      have hfd : fDst (map t) = fSrc t := by
        dsimp only [fDst, fSrc]
        rw [hget (map t) hmt_lt, hfold_hit es.length t (Nat.le_refl _) (by omega),
          hmap t (by omega)]
      rw [← hfd]
      have hsplit : ∀ (M : Nat), map t < M →
          (List.range M).foldl (fun acc j =>
            CComplex.cMul acc (if inImg (t + 1) j then fDst j else (1, 0))) (1, 0) =
          CComplex.cMul
            ((List.range M).foldl (fun acc j =>
              CComplex.cMul acc (if inImg t j then fDst j else (1, 0))) (1, 0))
            (fDst (map t)) := by
        intro M
        induction M with
        | zero => intro h; omega
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil]
          by_cases hmeq : m = map t
          · subst hmeq
            have hsame : (List.range (map t)).foldl (fun acc j =>
                CComplex.cMul acc (if inImg (t + 1) j then fDst j else (1, 0))) (1, 0) =
              (List.range (map t)).foldl (fun acc j =>
                CComplex.cMul acc (if inImg t j then fDst j else (1, 0))) (1, 0) := by
              have hgen : ∀ (xs : List Nat) (a : CComplex), (∀ j ∈ xs, j ≠ map t) →
                  xs.foldl (fun acc j =>
                    CComplex.cMul acc (if inImg (t + 1) j then fDst j else (1, 0))) a =
                  xs.foldl (fun acc j =>
                    CComplex.cMul acc (if inImg t j then fDst j else (1, 0))) a := by
                intro xs; induction xs with
                | nil => intro _ _; rfl
                | cons x xt ihx =>
                  intro a hne
                  have hxt : x ≠ map t := hne x (by simp)
                  have heqb : inImg (t + 1) x = inImg t x := by
                    cases hb1 : inImg (t + 1) x <;> cases hb2 : inImg t x
                    · rfl
                    · have ⟨i, hi, hm⟩ := (hinImg_iff t x).mp hb2
                      have htr := (hinImg_iff (t + 1) x).mpr ⟨i, by omega, hm⟩
                      rw [hb1] at htr; cases htr
                    · have ⟨i, hi, hm⟩ := (hinImg_iff (t + 1) x).mp hb1
                      have hne_i : i ≠ t := fun hit => hxt (hit ▸ hm).symm
                      have htr := (hinImg_iff t x).mpr ⟨i, by omega, hm⟩
                      rw [hb2] at htr; cases htr
                    · rfl
                  simp only [List.foldl_cons, heqb]
                  exact ihx _ (fun j hj => hne j (by simp [hj]))
              exact hgen _ (1, 0) (fun j hj => by rw [List.mem_range] at hj; omega)
            have hex1 : inImg (t + 1) (map t) = true :=
              (hinImg_iff (t + 1) (map t)).mpr ⟨t, Nat.lt_succ_self t, rfl⟩
            have hno0 : inImg t (map t) = false := by
              cases hb : inImg t (map t)
              · rfl
              · obtain ⟨i, hi, hm⟩ := (hinImg_iff t (map t)).mp hb
                have := hinj i t (by omega) (by omega) hm; omega
            rw [hsame]; simp only [hex1, hno0, Bool.false_eq_true, ↓reduceIte, cMul_one_pair]
          · have hltm : map t < m := by omega
            have heqb : inImg (t + 1) m = inImg t m := by
              cases hb1 : inImg (t + 1) m <;> cases hb2 : inImg t m
              · rfl
              · have ⟨i, hi, hm'⟩ := (hinImg_iff t m).mp hb2
                have htr := (hinImg_iff (t + 1) m).mpr ⟨i, by omega, hm'⟩
                rw [hb1] at htr; cases htr
              · have ⟨i, hi, hm'⟩ := (hinImg_iff (t + 1) m).mp hb1
                have hne_i : i ≠ t := fun hit => hmeq (hit ▸ hm').symm
                have htr := (hinImg_iff t m).mpr ⟨i, by omega, hm'⟩
                rw [hb2] at htr; cases htr
              · rfl
            rw [ihm hltm]; simp only [heqb]
            change (_ * fDst (map t)) * _ = (_ * _) * fDst (map t); grind
      exact hsplit nvDst hmt_lt
  rw [hpow_prod vDst 0 eDst, hpow_prod vSrc 0 es]
  simp only [Nat.zero_add, List.length_ofFn, eDst]
  rw [← hmain es.length (Nat.le_refl _)]
  have hgen : ∀ (xs : List Nat) (a : CComplex), (∀ j ∈ xs, j < nvDst) →
      xs.foldl (fun acc j => CComplex.cMul acc (fDst j)) a =
      xs.foldl (fun acc j =>
        CComplex.cMul acc (if inImg es.length j then fDst j else (1, 0))) a := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons x xt ihx =>
      intro a hlt'
      have hx : x < nvDst := hlt' x (by simp)
      simp only [List.foldl_cons]
      cases hex : inImg es.length x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfx : fDst x = (1, 0) := by
          dsimp only [fDst]
          rw [hget x hx, hfold_miss es.length x (fun i hi hm => by
            have htr := (hinImg_iff es.length x).mpr ⟨i, hi, hm⟩
            rw [hex] at htr; cases htr)]; rfl
        rw [hfx]
        exact ihx _ (fun j hj => hlt' j (by simp [hj]))
      · simp only [↓reduceIte]
        exact ihx _ (fun j hj => hlt' j (by simp [hj]))
  exact hgen (List.range nvDst) (1, 0) (fun j hj => List.mem_range.mp hj)

/-- Evaluating a single-variable monomial `x_pos^deg` in `nvars` yields `(v pos)^deg`. -/
public theorem evalMonomialCAux_single_var (v : Nat → CComplex) (nvars pos deg : Nat)
    (hpos : pos < nvars) :
    evalMonomialCAux v 0 (List.ofFn fun j : Fin nvars => if j.1 = pos then deg else 0) =
      caComplexPow (v pos) deg := by
  have hgen : ∀ (k idx : Nat),
      evalMonomialCAux v idx (List.ofFn fun j : Fin k => if idx + j.1 = pos then deg else 0) =
        if idx ≤ pos ∧ pos < idx + k then caComplexPow (v pos) deg else (1, 0) := by
    intro k
    induction k with
    | zero =>
      intro idx
      have hno : ¬ (idx ≤ pos ∧ pos < idx + 0) := by omega
      simp only [List.ofFn_zero, evalMonomialCAux, hno, ↓reduceIte]
    | succ t iht =>
      intro idx
      simp only [List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ, evalMonomialCAux]
      have hshift : (List.ofFn fun j : Fin t => if idx + (j.1 + 1) = pos then deg else 0) =
          (List.ofFn fun j : Fin t => if (idx + 1) + j.1 = pos then deg else 0) := by
        congr 1; funext j; simp only [show idx + (j.1 + 1) = (idx + 1) + j.1 by omega]
      rw [hshift, iht (idx + 1)]
      by_cases heq : idx = pos
      · subst heq
        have h1 : idx ≤ idx ∧ idx < idx + (t + 1) := ⟨Nat.le_refl _, by omega⟩
        have h2 : ¬ (idx + 1 ≤ idx ∧ idx < idx + 1 + t) := by omega
        simp only [↓reduceIte, h1, h2, cMul_one_pair, and_self]
      · simp only [heq, ↓reduceIte, caComplexPow, one_cMul_pair]
        have hiff : (idx + 1 ≤ pos ∧ pos < idx + 1 + t) ↔ (idx ≤ pos ∧ pos < idx + (t + 1)) := by
          omega
        simp only [hiff]
  have h0 := hgen nvars 0
  have ht0 : 0 ≤ pos ∧ pos < 0 + nvars := ⟨Nat.zero_le _, by omega⟩
  rw [ite_eq_left_iff.mpr (fun h => absurd ht0 h)] at h0
  simpa only [Nat.zero_add] using h0

/-- Constant monomial `[0, ..., 0]` evaluates to `(1, 0)`. -/
public theorem evalMonomialCAux_zeros (v : Nat → CComplex) (n : Nat) :
    evalMonomialCAux v 0 (List.replicate n 0) = (1, 0) := by
  have hgen : ∀ idx k, evalMonomialCAux v idx (List.replicate k 0) = (1, 0) := by
    intro idx k; induction k generalizing idx with
    | zero => rfl
    | succ t iht =>
      simp only [List.replicate_succ, evalMonomialCAux, caComplexPow, iht, one_cMul_pair]
  exact hgen 0 n

/-- Constant `fmpz_mpoly` with single term `(c, 0..0)` evaluates to `(ofRat c, 0)`. -/
public theorem evalMpolyC_const (v : Nat → CComplex) (nvars : Nat) (c : Int) :
    evalMpolyC ⟨nvars, [⟨c, List.replicate nvars 0⟩]⟩ v = (CReal.ofRat (c : Rat), 0) := by
  simp only [evalMpolyC, List.foldl_cons, List.foldl_nil, evalMonomialCAux_zeros,
    cMul_one_pair, zero_cAdd_pair]

/-- `evalZPolyC p z` equals `∑_{i=0}^{p.length-1} p[i] * z^i`. -/
public theorem evalZPolyC_eq_cSum (p : FmpzPoly) (z : CComplex) :
    evalZPolyC p z = cSum (fun i => CComplex.ofRat (p.getD i 0 : Rat) * caComplexPow z i)
      p.length := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalZPolyC, List.length_cons, ih]
    rw [cComplex_cMul_eq, cSum_mul_left]
    have hshift : ∀ (f : Nat → CComplex) (k : Nat),
        CComplex.cAdd (f 0) (cSum (fun j => f (j + 1)) k) = cSum f (k + 1) := fun f k => by
      induction k with
      | zero => simp only [cSum]; change f 0 + 0 = 0 + f 0; grind
      | succ t iht =>
        change f 0 + (cSum (fun j => f (j + 1)) t + f (t + 1)) = cSum f (t + 1) + f (t + 1)
        rw [← iht]; grind
    rw [← hshift (fun i => CComplex.ofRat ((c :: cs).getD i 0 : Rat) * caComplexPow z i) cs.length]
    congr 1
    · exact (cMul_one_pair (CReal.ofRat (c : Rat), 0)).symm
    · apply cSum_congr; intro j _
      simp only [List.getD_cons_succ, caComplexPow]
      change z * (CComplex.ofRat (cs.getD j 0 : Rat) * caComplexPow z j) =
        CComplex.ofRat (cs.getD j 0 : Rat) * (caComplexPow z j * z)
      grind

/-- Exact evaluation of a univariate `fmpz_mpoly` built from `fmpz_poly` at variable `pos`:
matches `ca_mpoly_from_fmpz_poly_var`! -/
public theorem evalMpolyC_fromZPolyVar (p : FmpzPoly) (v : Nat → CComplex) (pos nvars : Nat)
    (hpos : pos < nvars) :
    let terms : List MpolyTerm := (List.range p.length).reverse.filterMap fun i =>
      let c := p.getD i 0
      if c = 0 then none
      else some ⟨c, List.ofFn fun j : Fin nvars => if j.1 = pos then i else 0⟩
    evalMpolyC ⟨nvars, terms⟩ v = evalZPolyC p (v pos) := by
  intro terms
  have hfold : ∀ (idxs : List Nat) (acc : CComplex),
      (idxs.filterMap fun i =>
        let c := p.getD i 0
        if c = 0 then (none : Option MpolyTerm)
        else some ⟨c, List.ofFn fun j : Fin nvars => if j.1 = pos then i else 0⟩).foldl
        (fun a t => CComplex.cAdd a (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (evalMonomialCAux v 0 t.exp))) acc =
      idxs.foldl (fun a i =>
        CComplex.cAdd a (CComplex.cMul (CReal.ofRat (p.getD i 0 : Rat), 0)
          (caComplexPow (v pos) i))) acc := by
    intro idxs
    induction idxs with
    | nil => intro _; rfl
    | cons i rest ih =>
      intro acc
      simp only [List.filterMap_cons, List.foldl_cons]
      by_cases hc : p.getD i 0 = 0
      · simp only [hc, ↓reduceIte, Rat.intCast_zero, CReal.ofRat_zero]
        have h0 : CComplex.cAdd acc (CComplex.cMul (0, 0) (caComplexPow (v pos) i)) = acc := by
          change acc + 0 * caComplexPow (v pos) i = acc; grind
        rw [h0]; exact ih acc
      · simp only [hc, ↓reduceIte, List.foldl_cons, evalMonomialCAux_single_var v nvars pos i hpos]
        exact ih _
  have hrev : ∀ (l : List Nat) (f : Nat → CComplex) (acc : CComplex),
      l.reverse.foldl (fun a i => CComplex.cAdd a (f i)) acc =
      l.foldl (fun a i => CComplex.cAdd a (f i)) acc := by
    intro l f
    have hshift : ∀ (xs : List Nat) (a : CComplex),
        xs.foldl (fun u i => CComplex.cAdd u (f i)) a =
        CComplex.cAdd a (xs.foldl (fun u i => CComplex.cAdd u (f i)) (0, 0)) := by
      intro xs; induction xs with
      | nil => intro a; exact (cAdd_zero_pair a).symm
      | cons x xt ih =>
        intro a; simp only [List.foldl_cons, zero_cAdd_pair]
        rw [ih (CComplex.cAdd a (f x)), ih (f x), CComplex.cAdd_assoc]
    induction l with
    | nil => intro _; rfl
    | cons x xt ih =>
      intro acc
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih acc, hshift xt (CComplex.cAdd acc (f x)), hshift xt acc]
      change (acc + xt.foldl _ (0, 0)) + f x = (acc + f x) + xt.foldl _ (0, 0); grind
  have hsum : ∀ (k : Nat) (f : Nat → CComplex),
      (List.range k).foldl (fun a i => CComplex.cAdd a (f i)) (0, 0) = cSum f k := fun k f => by
    induction k with
    | zero => rfl
    | succ t iht =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, iht]; rfl
  unfold evalMpolyC; dsimp only [terms]
  rw [hfold, hrev, hsum, evalZPolyC_eq_cSum]; rfl

/-- Exact complex conjugate of `evalQPolyC p z` equals `evalQPolyC p (cConj z)`. -/
public theorem cConj_evalQPolyC (p : FmpqPoly) (z : CComplex) :
    CComplex.cConj (evalQPolyC p z) = evalQPolyC p (CComplex.cConj z) := by
  induction p with
  | nil =>
    simp only [evalQPolyC, CComplex.cConj]
    apply CComplex.ext <;> dsimp only <;> grind
  | cons c cs ih =>
    simp only [evalQPolyC]
    have hstep : CComplex.cConj (CComplex.cAdd (CReal.ofRat c, 0)
        (CComplex.cMul z (evalQPolyC cs z))) =
        CComplex.cAdd (CReal.ofRat c, 0)
          (CComplex.cMul (CComplex.cConj z) (CComplex.cConj (evalQPolyC cs z))) := by
      apply CComplex.ext <;> dsimp only [CComplex.cConj, CComplex.cAdd, CComplex.cMul] <;> grind
    rw [hstep, ih]

/-- Exact complex conjugate of `evalMpolyC p env` equals `evalMpolyC p (fun i => cConj (env i))`. -/
public theorem cConj_evalMpolyC (p : FmpzMpoly) (env : Nat → CComplex) :
    CComplex.cConj (evalMpolyC p env) = evalMpolyC p (fun i => CComplex.cConj (env i)) := by
  have hpow : ∀ (z : CComplex) (n : Nat),
      CComplex.cConj (caComplexPow z n) = caComplexPow (CComplex.cConj z) n := fun z n => by
    induction n with
    | zero => simp only [caComplexPow, CComplex.cConj]; apply CComplex.ext <;> dsimp only <;> grind
    | succ k ih =>
      simp only [caComplexPow]
      have hstep : CComplex.cConj (CComplex.cMul (caComplexPow z k) z) =
          CComplex.cMul (CComplex.cConj (caComplexPow z k)) (CComplex.cConj z) := by
        apply CComplex.ext <;> dsimp only [CComplex.cConj, CComplex.cMul] <;> grind
      rw [hstep, ih]
  have hmon : ∀ (idx : Nat) (es : List Nat),
      CComplex.cConj (evalMonomialCAux env idx es) =
        evalMonomialCAux (fun i => CComplex.cConj (env i)) idx es := by
    intro idx es; induction es generalizing idx with
    | nil =>
      simp only [evalMonomialCAux, CComplex.cConj]; apply CComplex.ext <;> dsimp only <;> grind
    | cons e rest ih =>
      simp only [evalMonomialCAux]
      rw [show CComplex.cConj (CComplex.cMul (caComplexPow (env idx) e)
          (evalMonomialCAux env (idx + 1) rest)) =
          CComplex.cMul (CComplex.cConj (caComplexPow (env idx) e))
            (CComplex.cConj (evalMonomialCAux env (idx + 1) rest)) by
        apply CComplex.ext <;> dsimp only [CComplex.cConj, CComplex.cMul] <;> grind]
      rw [hpow, ih]
  have hfold : ∀ (ts : List MpolyTerm) (acc : CComplex),
      CComplex.cConj (ts.foldl (fun a t => CComplex.cAdd a
        (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0) (evalMonomialCAux env 0 t.exp))) acc) =
      ts.foldl (fun a t => CComplex.cAdd a
        (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (evalMonomialCAux (fun i => CComplex.cConj (env i)) 0 t.exp))) (CComplex.cConj acc) := by
    intro ts; induction ts with
    | nil => intro _; rfl
    | cons t rest ih =>
      intro acc; simp only [List.foldl_cons, ih]
      congr 1; rw [← hmon]
      simp only [CComplex.cConj, CComplex.cAdd, CComplex.cMul]
      apply CComplex.ext <;> dsimp only <;> grind
  unfold evalMpolyC
  rw [hfold]
  congr 1
  simp only [CComplex.cConj]; apply CComplex.ext <;> dsimp only <;> grind

/-- Exact complex conjugate of `caComplexDiv a b`. -/
public theorem cConj_caComplexDiv (a b : CComplex) :
    CComplex.cConj (caComplexDiv a b) = caComplexDiv (CComplex.cConj a) (CComplex.cConj b) := by
  unfold caComplexDiv caComplexInv CComplex.cConj CComplex.cMul
  apply CComplex.ext <;> dsimp only <;> grind

/-- `re(z) = (z + conj(z)) / 2` and `im(z) = (z - conj(z)) / (2i)` and `|z|^2 = z * conj(z)`. -/
public theorem cComplex_re_eq_half_add_conj (z : CComplex) :
    caComplexDiv (CComplex.cAdd z (CComplex.cConj z)) (CReal.ofRat 2, 0) = (z.1, 0) := by
  rw [cComplex_cDiv_eq_iff (fun h => by
    have := congrArg Prod.fst h
    have := (CReal.ofRat_inj (p := 2) (q := 0)).mp this; grind)]
  apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cConj, CComplex.cMul] <;> grind

public theorem cComplex_im_eq_div_two_i (z : CComplex) :
    caComplexDiv (CComplex.cSub z (CComplex.cConj z)) (0, CReal.ofRat 2) = (z.2, 0) := by
  rw [cComplex_cDiv_eq_iff (fun h => by
    have := congrArg Prod.snd h
    have := (CReal.ofRat_inj (p := 2) (q := 0)).mp this; grind)]
  apply CComplex.ext <;> dsimp only [CComplex.cSub, CComplex.cConj, CComplex.cMul] <;> grind

public theorem cComplex_abs2_eq_mul_conj (z : CComplex) :
    CComplex.cMul z (CComplex.cConj z) = (z.1 * z.1 + z.2 * z.2, 0) := by
  apply CComplex.ext <;> dsimp only [CComplex.cMul, CComplex.cConj] <;> grind

/-- Principal `caComplexSqrt` of a non-negative real `(a, 0)` is `(cSqrt a, 0)`. -/
public theorem caComplexSqrt_real_nonneg {a : CReal} (ha : 0 ≤ a) :
    caComplexSqrt (a, 0) = (cSqrt a, 0) := by
  unfold caComplexSqrt caComplexAbs; dsimp only
  have hle : (0 : CReal) ≤ 0 := CReal.le_refl 0
  simp only [hle, ↓reduceIte]
  have hr : cSqrt (a * a + 0 * 0) = a := by
    have h0 : a * a + 0 * 0 = a * a := by grind
    rw [h0]; exact CReal.eq_of_sq_eq (cSqrt_nonneg _) ha (cSqrt_mul_self (CReal.sq_nonneg a))
  rw [hr]
  apply CComplex.ext
  · have h1 : CReal.ofRat (1 / 2) * (a + a) = a := by grind
    rw [h1]
  · have h2 : CReal.ofRat (1 / 2) * (a - a) = 0 := by grind
    rw [h2]; exact CReal.eq_of_sq_eq (cSqrt_nonneg _) (CReal.le_refl 0)
      (by rw [cSqrt_mul_self (CReal.le_refl 0), CReal.zero_mul])

/-- Principal `caComplexSqrt` of a negative real `(a, 0)` (`a < 0`) is `(0, cSqrt (-a))`. -/
public theorem caComplexSqrt_real_neg {a : CReal} (ha : a < 0) :
    caComplexSqrt (a, 0) = (0, cSqrt (-a)) := by
  unfold caComplexSqrt caComplexAbs; dsimp only
  have hle : (0 : CReal) ≤ 0 := CReal.le_refl 0
  simp only [hle, ↓reduceIte]
  have hna : 0 ≤ -a := by grind
  have hr : cSqrt (a * a + 0 * 0) = -a := by
    have h0 : a * a + 0 * 0 = (-a) * (-a) := by grind
    rw [h0]; exact CReal.eq_of_sq_eq (cSqrt_nonneg _) hna (cSqrt_mul_self (CReal.sq_nonneg (-a)))
  rw [hr]
  apply CComplex.ext
  · have h1 : CReal.ofRat (1 / 2) * (-a + a) = 0 := by grind
    rw [h1]; exact CReal.eq_of_sq_eq (cSqrt_nonneg _) (CReal.le_refl 0)
      (by rw [cSqrt_mul_self (CReal.le_refl 0), CReal.zero_mul])
  · have h2 : CReal.ofRat (1 / 2) * (-a - a) = -a := by grind
    rw [h2]

/-- If `w * w = z`, then `w = caComplexSqrt z ∨ w = -caComplexSqrt z`. -/
public theorem sq_eq_iff_pm_caComplexSqrt {w z : CComplex} :
    CComplex.cMul w w = z ↔ w = caComplexSqrt z ∨ w = CComplex.cNeg (caComplexSqrt z) := by
  constructor
  · intro h
    have hs := caComplexSqrt_mul_self z
    have hfac : (w - caComplexSqrt z) * (w + caComplexSqrt z) = 0 := by
      have h1 : (w - caComplexSqrt z) * (w + caComplexSqrt z) =
          w * w - caComplexSqrt z * caComplexSqrt z := by grind
      have h2 : w * w = z := h
      have h3 : caComplexSqrt z * caComplexSqrt z = z := hs
      rw [h1, h2, h3]; grind
    rcases CComplex.cMul_eq_zero_iff.mp hfac with h1 | h2
    · exact Or.inl (by
        apply CComplex.ext
        · have := congrArg Prod.fst h1; change w.1 - (caComplexSqrt z).1 = 0 at this; grind
        · have := congrArg Prod.snd h1; change w.2 - (caComplexSqrt z).2 = 0 at this; grind)
    · exact Or.inr (by
        apply CComplex.ext
        · have := congrArg Prod.fst h2; change w.1 + (caComplexSqrt z).1 = 0 at this
          dsimp only [CComplex.cNeg]; grind
        · have := congrArg Prod.snd h2; change w.2 + (caComplexSqrt z).2 = 0 at this
          dsimp only [CComplex.cNeg]; grind)
  · rintro (rfl | rfl)
    · exact caComplexSqrt_mul_self z
    · have : CComplex.cMul (CComplex.cNeg (caComplexSqrt z)) (CComplex.cNeg (caComplexSqrt z)) =
          CComplex.cMul (caComplexSqrt z) (caComplexSqrt z) := by
        apply CComplex.ext <;> dsimp only [CComplex.cMul, CComplex.cNeg] <;> grind
      rw [this]; exact caComplexSqrt_mul_self z

/-- Soundness of `ca_certify_sqrt_sign`: if `w^2 = z`, and `tb ∋ √z`, `cb ∋ w`, `ncb ∋ -w`,
then non-overlap with `ncb` certifies `w = +√z`, non-overlap with `cb` certifies `-w = +√z`! -/
public theorem caCertifySqrtSign_pos {w z : CComplex} {tb ncb : AcbVal}
    (hsq : CComplex.cMul w w = z)
    (htb : tb.contains (caComplexSqrt z))
    (hncb : ncb.contains (CComplex.cNeg w))
    (hdisj : ¬ AcbVal.overlaps ncb tb) : w = caComplexSqrt z := by
  rcases sq_eq_iff_pm_caComplexSqrt.mp hsq with h | h
  · exact h
  · exfalso; apply hdisj
    have hnw : CComplex.cNeg w = caComplexSqrt z := by
      rw [h]; apply CComplex.ext <;> dsimp only [CComplex.cNeg] <;> grind
    exact ⟨caComplexSqrt z, hnw ▸ hncb, htb⟩

public theorem caCertifySqrtSign_neg {w z : CComplex} {tb cb : AcbVal}
    (hsq : CComplex.cMul w w = z)
    (htb : tb.contains (caComplexSqrt z))
    (hcb : cb.contains w)
    (hdisj : ¬ AcbVal.overlaps cb tb) : CComplex.cNeg w = caComplexSqrt z := by
  rcases sq_eq_iff_pm_caComplexSqrt.mp hsq with h | h
  · exfalso; exact hdisj ⟨caComplexSqrt z, h ▸ hcb, htb⟩
  · rw [h]; apply CComplex.ext <;> dsimp only [CComplex.cNeg] <;> grind

/-- Quadratic denesting (Case 1, Gaussian `a + b*i`, `c^2 = a^2 + b^2`, `c ≥ 0`):
`(√((c+a)/2) + sgn(b)*i*√((c-a)/2))^2 = a + b*i`. -/
public theorem caSqrt_denest_gauss_sq {a b c : Rat} (hc : 0 ≤ c) (hnorm : c * c = a * a + b * b) :
    let u := cSqrt (CReal.ofRat ((c + a) / 2))
    let v := cSqrt (CReal.ofRat ((c - a) / 2))
    let w : CComplex := if b < 0 then (u, -v) else (u, v)
    w = caComplexSqrt (CReal.ofRat a, CReal.ofRat b) := by
  intro u v w
  have habs : caComplexAbs (CReal.ofRat a, CReal.ofRat b) = CReal.ofRat c := by
    unfold caComplexAbs; dsimp only
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add, ← hnorm, CReal.ofRat_mul]
    exact CReal.eq_of_sq_eq (cSqrt_nonneg _) ((CReal.ofRat_le_iff 0 c).mpr hc)
      (cSqrt_mul_self (CReal.sq_nonneg _))
  unfold caComplexSqrt; dsimp only [caComplexAbs]
  rw [show cSqrt (CReal.ofRat a * CReal.ofRat a + CReal.ofRat b * CReal.ofRat b) = CReal.ofRat c
    from habs]
  have h1 : CReal.ofRat (1 / 2) * (CReal.ofRat c + CReal.ofRat a) = CReal.ofRat ((c + a) / 2) := by
    rw [← CReal.ofRat_add, ← CReal.ofRat_mul]; congr 1; grind
  have h2 : CReal.ofRat (1 / 2) * (CReal.ofRat c - CReal.ofRat a) = CReal.ofRat ((c - a) / 2) := by
    rw [← CReal.ofRat_sub, ← CReal.ofRat_mul]; congr 1; grind
  rw [h1, h2]
  by_cases hb : b < 0
  · have hnb : ¬ (0 : CReal) ≤ CReal.ofRat b := fun h => by
      have := (CReal.ofRat_le_iff 0 b).mp h; grind
    simp only [w, u, v, hb, hnb, ↓reduceIte]
  · have hpb : (0 : CReal) ≤ CReal.ofRat b := (CReal.ofRat_le_iff 0 b).mpr (by grind)
    simp only [w, u, v, hb, hpb, ↓reduceIte]

/-- Quadratic denesting (Case 2, real quadratic `a + b*√d`, `d > 0`, `a > 0`, `c^2 = a^2 - d*b^2`):
`(√((a+c)/2) + sgn(b)*√((a-c)/2))^2 = a + b*√d`! -/
public theorem caSqrt_denest_quad_sq {a b c d : Rat} (hd : 0 < d) (ha : 0 < a) (hc : 0 ≤ c)
    (hamc : 0 ≤ (a - c) / 2) (hnorm : c * c = a * a - d * (b * b)) :
    let u := cSqrt (CReal.ofRat ((a + c) / 2))
    let v := cSqrt (CReal.ofRat ((a - c) / 2))
    let w : CReal := if b < 0 then u - v else u + v
    w * w = CReal.ofRat a + CReal.ofRat b * cSqrt (CReal.ofRat d) := by
  intro u v w
  have hapc : 0 ≤ (a + c) / 2 := by grind
  have hu2 : u * u = CReal.ofRat ((a + c) / 2) :=
    cSqrt_mul_self ((CReal.ofRat_le_iff 0 _).mpr hapc)
  have hv2 : v * v = CReal.ofRat ((a - c) / 2) :=
    cSqrt_mul_self ((CReal.ofRat_le_iff 0 _).mpr hamc)
  have huv_sq : (CReal.ofRat 2 * (u * v)) * (CReal.ofRat 2 * (u * v)) =
      (CReal.ofRat b * cSqrt (CReal.ofRat d)) * (CReal.ofRat b * cSqrt (CReal.ofRat d)) := by
    have h4 : (CReal.ofRat 2 * (u * v)) * (CReal.ofRat 2 * (u * v)) =
        CReal.ofRat 4 * ((u * u) * (v * v)) := by
      have : CReal.ofRat 4 = CReal.ofRat 2 * CReal.ofRat 2 := by
        rw [← CReal.ofRat_mul]; congr 1; grind
      rw [this]; grind
    rw [h4, hu2, hv2, ← CReal.ofRat_mul, ← CReal.ofRat_mul]
    have hsd : cSqrt (CReal.ofRat d) * cSqrt (CReal.ofRat d) = CReal.ofRat d :=
      cSqrt_mul_self ((CReal.ofRat_le_iff 0 _).mpr (by grind))
    have hR : (CReal.ofRat b * cSqrt (CReal.ofRat d)) * (CReal.ofRat b * cSqrt (CReal.ofRat d)) =
        CReal.ofRat (b * b * d) := by
      have : (CReal.ofRat b * cSqrt (CReal.ofRat d)) * (CReal.ofRat b * cSqrt (CReal.ofRat d)) =
          (CReal.ofRat b * CReal.ofRat b) * (cSqrt (CReal.ofRat d) * cSqrt (CReal.ofRat d)) := by
        grind
      rw [this, hsd, ← CReal.ofRat_mul, ← CReal.ofRat_mul]
    rw [hR]; congr 1; grind
  have huv_nn : 0 ≤ CReal.ofRat 2 * (u * v) :=
    CReal.mul_nonneg ((CReal.ofRat_le_iff 0 2).mpr (by decide))
      (CReal.mul_nonneg (cSqrt_nonneg _) (cSqrt_nonneg _))
  by_cases hb : b < 0
  · simp only [w, hb, ↓reduceIte]
    have hnb : 0 ≤ -(CReal.ofRat b * cSqrt (CReal.ofRat d)) := by
      have hb0 : 0 ≤ CReal.ofRat (-b) := (CReal.ofRat_le_iff 0 _).mpr (by grind)
      have := CReal.mul_nonneg hb0 (cSqrt_nonneg (CReal.ofRat d))
      rw [CReal.ofRat_neg] at this; grind
    have h2uv : CReal.ofRat 2 * (u * v) = -(CReal.ofRat b * cSqrt (CReal.ofRat d)) := by
      apply CReal.eq_of_sq_eq huv_nn hnb
      rw [huv_sq]; grind
    have hsum : u * u + v * v = CReal.ofRat a := by
      rw [hu2, hv2, ← CReal.ofRat_add]; congr 1; grind
    have hexp : (u - v) * (u - v) = (u * u + v * v) - CReal.ofRat 2 * (u * v) := by grind
    rw [hexp, hsum, h2uv]; grind
  · simp only [w, hb, ↓reduceIte]
    have hpb : 0 ≤ CReal.ofRat b * cSqrt (CReal.ofRat d) :=
      CReal.mul_nonneg ((CReal.ofRat_le_iff 0 _).mpr (by grind)) (cSqrt_nonneg _)
    have h2uv : CReal.ofRat 2 * (u * v) = CReal.ofRat b * cSqrt (CReal.ofRat d) :=
      CReal.eq_of_sq_eq huv_nn hpb huv_sq
    have hsum : u * u + v * v = CReal.ofRat a := by
      rw [hu2, hv2, ← CReal.ofRat_add]; congr 1; grind
    have hexp : (u + v) * (u + v) = (u * u + v * v) + CReal.ofRat 2 * (u * v) := by grind
    rw [hexp, hsum, h2uv]

/-! ## 6. Parametric Transcendental Identities (`CaTransLaws`) -/

/-- Minimal textbook real-analysis identities over `Ref/Real.lean`'s opaque transcendental defs
(`0` `sorry`, `<= std3`; matching `AcbMath.RealTransLaws` & `QqbarAuxMath.QqbarTrigLaws`). -/
structure CaTransLaws : Prop where
  cPi_gt_three : CReal.ofRat 3 < cPi
  cExp_zero : cExp 0 = 1
  cExp_pos : ∀ x : CReal, (0 : CReal) < cExp x
  cExp_add : ∀ x y : CReal, cExp (x + y) = cExp x * cExp y
  cSin_zero : cSin 0 = 0
  cCos_zero : cCos 0 = 1
  cSin_neg : ∀ x : CReal, cSin (-x) = -cSin x
  cCos_neg : ∀ x : CReal, cCos (-x) = cCos x
  cSin_cCos_add : ∀ x y : CReal,
    cSin (x + y) = cSin x * cCos y + cCos x * cSin y ∧
    cCos (x + y) = cCos x * cCos y - cSin x * cSin y
  cSin_cCos_half_pi : cSin (CReal.ofRat (1 / 2) * cPi) = 1 ∧ cCos (CReal.ofRat (1 / 2) * cPi) = 0
  cSin_pos_of_pos_lt_pi : ∀ θ : CReal, (0 : CReal) < θ → θ < cPi → (0 : CReal) < cSin θ
  cLog_cExp : ∀ x : CReal, cLog (cExp x) = x
  cExp_cLog : ∀ x : CReal, (0 : CReal) < x → cExp (cLog x) = x
  cLog_two : cLog (CReal.ofRat 2) = cLog2
  cAtan_zero : cAtan 0 = 0
  cAtan_neg : ∀ x : CReal, cAtan (-x) = -cAtan x
  cAtan_lt_half_pi : ∀ x : CReal, cAtan x < CReal.ofRat (1 / 2) * cPi
  cSin_cCos_cAtan : ∀ x : CReal,
    cSin (cAtan x) = x / cSqrt (1 + x * x) ∧ cCos (cAtan x) = 1 / cSqrt (1 + x * x)

theorem CaTransLaws.cPi_pos (hT : CaTransLaws) : (0 : CReal) < cPi := by
  have h03 : (0 : CReal) < CReal.ofRat 3 := (cReal_ofRat_lt_iff 0 3).mpr (by decide)
  have h3 := hT.cPi_gt_three
  exact ⟨by grind, fun heq => by grind⟩

theorem CaTransLaws.cSin_sq_add_cCos_sq (hT : CaTransLaws) (x : CReal) :
    cSin x * cSin x + cCos x * cCos x = 1 := by
  have h := (hT.cSin_cCos_add x (-x)).2
  rw [CReal.add_neg_cancel, hT.cCos_zero, hT.cCos_neg, hT.cSin_neg] at h
  grind

theorem CaTransLaws.cSin_cCos_pi (hT : CaTransLaws) : cSin cPi = 0 ∧ cCos cPi = -1 := by
  have h := hT.cSin_cCos_add (CReal.ofRat (1 / 2) * cPi) (CReal.ofRat (1 / 2) * cPi)
  rw [show CReal.ofRat (1 / 2) * cPi + CReal.ofRat (1 / 2) * cPi = cPi by grind,
    hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2] at h
  exact ⟨by grind, by grind⟩

theorem CaTransLaws.cSin_cCos_two_pi (hT : CaTransLaws) :
    cSin (CReal.ofRat 2 * cPi) = 0 ∧ cCos (CReal.ofRat 2 * cPi) = 1 := by
  have h := hT.cSin_cCos_add cPi cPi
  have hp := hT.cSin_cCos_pi
  rw [show cPi + cPi = CReal.ofRat 2 * cPi by grind, hp.1, hp.2] at h
  exact ⟨by grind, by grind⟩

theorem CaTransLaws.caComplexExp_zero (hT : CaTransLaws) : caComplexExp (0, 0) = (1, 0) := by
  unfold caComplexExp; dsimp only
  rw [hT.cExp_zero, hT.cCos_zero, hT.cSin_zero]
  apply CComplex.ext <;> dsimp only <;> grind

theorem CaTransLaws.caComplexExp_add (hT : CaTransLaws) (z w : CComplex) :
    caComplexExp (CComplex.cAdd z w) = CComplex.cMul (caComplexExp z) (caComplexExp w) := by
  unfold caComplexExp CComplex.cAdd CComplex.cMul; dsimp only
  have ha := hT.cSin_cCos_add z.2 w.2
  rw [hT.cExp_add, ha.1, ha.2]
  apply CComplex.ext <;> dsimp only <;> grind

theorem CaTransLaws.caComplexExp_ne_zero (hT : CaTransLaws) (z : CComplex) :
    caComplexExp z ≠ (0, 0) := by
  intro h0
  have hre : cExp z.1 * cCos z.2 = 0 := congrArg Prod.fst h0
  have him : cExp z.1 * cSin z.2 = 0 := congrArg Prod.snd h0
  have hexp : cExp z.1 ≠ 0 := (hT.cExp_pos z.1).2.symm
  have hcos : cCos z.2 = 0 := by grind
  have hsin : cSin z.2 = 0 := by grind
  have h1 := hT.cSin_sq_add_cCos_sq z.2
  rw [hsin, hcos] at h1; grind

theorem CaTransLaws.caComplexExp_neg (hT : CaTransLaws) (z : CComplex) :
    caComplexExp (CComplex.cNeg z) = caComplexInv (caComplexExp z) := by
  have hne := hT.caComplexExp_ne_zero z
  have hsum : CComplex.cAdd z (CComplex.cNeg z) = (0, 0) := by
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cNeg] <;> grind
  have hm := hT.caComplexExp_add z (CComplex.cNeg z)
  rw [hsum, hT.caComplexExp_zero] at hm
  have h := CComplex.cMul_assoc (caComplexInv (caComplexExp z)) (caComplexExp z)
    (caComplexExp (CComplex.cNeg z))
  rw [cComplex_cInv_mul_self hne, one_cMul_pair, ← hm, cMul_one_pair] at h
  exact h

theorem CaTransLaws.caComplexExp_mul_nat (hT : CaTransLaws) (z : CComplex) (n : Nat) :
    caComplexExp (CComplex.cMul (CReal.ofRat (n : Rat), 0) z) =
      caComplexPow (caComplexExp z) n := by
  induction n with
  | zero =>
    simp only [caComplexPow, Rat.natCast_ofNat, CReal.ofRat_zero]
    have : CComplex.cMul (0, 0) z = (0, 0) := CComplex.zero_cMul z
    rw [this]; exact hT.caComplexExp_zero
  | succ k ih =>
    simp only [caComplexPow, ← ih]
    have hadd : CComplex.cMul (CReal.ofRat ((k + 1 : Nat) : Rat), 0) z =
        CComplex.cAdd (CComplex.cMul (CReal.ofRat (k : Rat), 0) z) z := by
      apply CComplex.ext
      · dsimp only [CComplex.cMul, CComplex.cAdd]; rw [Rat.natCast_add, CReal.ofRat_add]; grind
      · dsimp only [CComplex.cMul, CComplex.cAdd]; rw [Rat.natCast_add, CReal.ofRat_add]; grind
    rw [hadd, hT.caComplexExp_add]

theorem CaTransLaws.caComplexExp_mul_int (hT : CaTransLaws) (z : CComplex) (m : Int) :
    caComplexExp (CComplex.cMul (CReal.ofRat (m : Rat), 0) z) =
      caComplexZPow (caComplexExp z) m := by
  by_cases hm : 0 ≤ m
  · have he : m = (m.toNat : Int) := by omega
    rw [he, caComplexZPow_nat, Rat.intCast_natCast]
    exact hT.caComplexExp_mul_nat z m.toNat
  · have he : m = -((-m).toNat : Int) := by omega
    rw [he, caComplexZPow_neg (hT.caComplexExp_ne_zero z), caComplexZPow_nat,
      Rat.intCast_neg, Rat.intCast_natCast, CReal.ofRat_neg]
    have hneg : CComplex.cMul (-CReal.ofRat (((-m).toNat : Nat) : Rat), 0) z =
        CComplex.cNeg (CComplex.cMul (CReal.ofRat (((-m).toNat : Nat) : Rat), 0) z) := by
      apply CComplex.ext <;> dsimp only [CComplex.cMul, CComplex.cNeg] <;> grind
    rw [hneg, hT.caComplexExp_neg, hT.caComplexExp_mul_nat]

theorem CaTransLaws.caComplexCos_eq_exp (hT : CaTransLaws) (z : CComplex) :
    caComplexCos z =
      caComplexDiv
        (CComplex.cAdd (caComplexExp (-z.2, z.1)) (caComplexInv (caComplexExp (-z.2, z.1))))
        (CReal.ofRat 2, 0) := by
  rw [← hT.caComplexExp_neg]
  have h2nz : (CReal.ofRat 2, (0 : CReal)) ≠ (0, 0) := fun h => by
    have := (CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.fst h); grind
  rw [eq_comm, cComplex_cDiv_eq_iff h2nz]
  unfold caComplexCos caComplexExp CComplex.cNeg CComplex.cAdd CComplex.cMul
  dsimp only
  rw [hT.cCos_neg, hT.cSin_neg, CReal.neg_neg]
  apply CComplex.ext <;> dsimp only <;> grind

theorem CaTransLaws.caComplexSin_eq_exp (hT : CaTransLaws) (z : CComplex) :
    caComplexSin z =
      caComplexDiv
        (CComplex.cSub (caComplexExp (-z.2, z.1)) (caComplexInv (caComplexExp (-z.2, z.1))))
        (0, CReal.ofRat 2) := by
  rw [← hT.caComplexExp_neg]
  have h2inz : ((0 : CReal), CReal.ofRat 2) ≠ (0, 0) := fun h => by
    have := (CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.snd h); grind
  rw [eq_comm, cComplex_cDiv_eq_iff h2inz]
  unfold caComplexSin caComplexExp CComplex.cNeg CComplex.cSub CComplex.cMul
  dsimp only
  rw [hT.cCos_neg, hT.cSin_neg, CReal.neg_neg]
  apply CComplex.ext <;> dsimp only <;> grind

theorem CaTransLaws.caComplexExp_log (hT : CaTransLaws) {z : CComplex} (hz : z ≠ (0, 0)) :
    caComplexExp (caComplexLog z) = z := by
  unfold caComplexLog caComplexExp; dsimp only
  have hnsq_pos : (0 : CReal) < z.1 * z.1 + z.2 * z.2 := by
    have hnn : 0 ≤ z.1 * z.1 + z.2 * z.2 :=
      CReal.add_nonneg (CReal.sq_nonneg z.1) (CReal.sq_nonneg z.2)
    refine ⟨hnn, fun h0 => hz ?_⟩
    have h1 : z.1 * z.1 = 0 := by have := CReal.sq_nonneg z.1; have := CReal.sq_nonneg z.2; grind
    have h2 : z.2 * z.2 = 0 := by grind
    exact CComplex.ext (by grind) (by grind)
  have hr_pos : (0 : CReal) < caComplexAbs z := by
    unfold caComplexAbs
    refine ⟨cSqrt_nonneg _, fun h0 => ?_⟩
    have hsq := cSqrt_mul_self hnsq_pos.1
    rw [← h0, CReal.zero_mul] at hsq
    exact hnsq_pos.2 hsq
  have hr_sq : caComplexAbs z * caComplexAbs z = z.1 * z.1 + z.2 * z.2 :=
    cSqrt_mul_self hnsq_pos.1
  rw [hT.cExp_cLog _ hr_pos]
  unfold caComplexArg
  by_cases hxp : (0 : CReal) < z.1
  · simp only [hxp, ↓reduceIte]
    have hxne : z.1 ≠ 0 := hxp.2.symm
    have hrad : cSqrt (1 + (z.2 / z.1) * (z.2 / z.1)) = caComplexAbs z / z.1 := by
      have hnn1 : 0 ≤ 1 + (z.2 / z.1) * (z.2 / z.1) := by
        have := CReal.sq_nonneg (z.2 / z.1); grind
      have hnn2 : 0 ≤ caComplexAbs z / z.1 := by
        rw [CReal.div_eq_mul_inv]
        exact CReal.mul_nonneg hr_pos.1
          ((Lean.Grind.Field.IsOrdered.inv_pos_iff (a := z.1)).mpr hxp).1
      apply CReal.eq_of_sq_eq (cSqrt_nonneg _) hnn2
      rw [cSqrt_mul_self hnn1]
      have hmul : (caComplexAbs z / z.1) * (caComplexAbs z / z.1) =
          (caComplexAbs z * caComplexAbs z) / (z.1 * z.1) := by grind
      rw [hmul, hr_sq]; grind
    have hsc := hT.cSin_cCos_cAtan (z.2 / z.1)
    rw [hsc.1, hsc.2, hrad]
    have hrne : caComplexAbs z ≠ 0 := hr_pos.2.symm
    apply CComplex.ext <;> dsimp only <;> grind
  · by_cases hxn : z.1 < 0
    · simp only [hxp, hxn, ↓reduceIte]
      have hxne : z.1 ≠ 0 := hxn.2
      have hnxp : (0 : CReal) < -z.1 := by grind
      have hrad : cSqrt (1 + (z.2 / z.1) * (z.2 / z.1)) = caComplexAbs z / (-z.1) := by
        have hnn1 : 0 ≤ 1 + (z.2 / z.1) * (z.2 / z.1) := by
          have := CReal.sq_nonneg (z.2 / z.1); grind
        have hnn2 : 0 ≤ caComplexAbs z / (-z.1) := by
          rw [CReal.div_eq_mul_inv]
          exact CReal.mul_nonneg hr_pos.1
            ((Lean.Grind.Field.IsOrdered.inv_pos_iff (a := -z.1)).mpr hnxp).1
        apply CReal.eq_of_sq_eq (cSqrt_nonneg _) hnn2
        rw [cSqrt_mul_self hnn1]
        have hmul : (caComplexAbs z / (-z.1)) * (caComplexAbs z / (-z.1)) =
            (caComplexAbs z * caComplexAbs z) / (z.1 * z.1) := by grind
        rw [hmul, hr_sq]; grind
      have hsc := hT.cSin_cCos_cAtan (z.2 / z.1)
      have hpi := hT.cSin_cCos_pi
      have hrne : caComplexAbs z ≠ 0 := hr_pos.2.symm
      by_cases hy : 0 ≤ z.2
      · simp only [hy, ↓reduceIte]
        have ha := hT.cSin_cCos_add (cAtan (z.2 / z.1)) cPi
        rw [ha.1, ha.2, hpi.1, hpi.2, hsc.1, hsc.2, hrad]
        apply CComplex.ext <;> dsimp only <;> grind
      · simp only [hy, ↓reduceIte]
        have ha := hT.cSin_cCos_add (cAtan (z.2 / z.1)) (-cPi)
        rw [CReal.sub_eq_add_neg, ha.1, ha.2, hT.cSin_neg, hT.cCos_neg, hpi.1, hpi.2,
          hsc.1, hsc.2, hrad]
        apply CComplex.ext <;> dsimp only <;> grind
    · have hx0 : z.1 = 0 := by
        rcases CReal.le_total 0 z.1 with h1 | h2
        · apply Classical.byContradiction; intro hne; exact hxp ⟨h1, fun heq => hne heq.symm⟩
        · apply Classical.byContradiction; intro hne; exact hxn ⟨h2, hne⟩
      simp only [hxp, hxn, ↓reduceIte]
      by_cases hyp : (0 : CReal) < z.2
      · simp only [hyp, ↓reduceIte, hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2]
        have hr : caComplexAbs z = z.2 :=
          CReal.eq_of_sq_eq hr_pos.1 hyp.1 (by rw [hr_sq, hx0]; grind)
        apply CComplex.ext
        · change caComplexAbs z * 0 = z.1; rw [hx0]; grind
        · change caComplexAbs z * 1 = z.2; rw [hr]; grind
      · have hyn : z.2 < 0 := by
          rcases CReal.le_total 0 z.2 with h1 | h2
          · by_cases hy0 : z.2 = 0
            · exact absurd (CComplex.ext hx0 hy0) hz
            · exact absurd ⟨h1, fun heq => hy0 heq.symm⟩ hyp
          · exact ⟨h2, fun hy0 => hz (CComplex.ext hx0 hy0)⟩
        simp only [hyp, hyn, ↓reduceIte, hT.cCos_neg, hT.cSin_neg,
          hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2]
        have hr : caComplexAbs z = -z.2 :=
          CReal.eq_of_sq_eq hr_pos.1 (by grind) (by rw [hr_sq, hx0]; grind)
        apply CComplex.ext
        · change caComplexAbs z * 0 = z.1; rw [hx0]; grind
        · change caComplexAbs z * -1 = z.2; rw [hr]; grind

theorem CaTransLaws.cLog_mul_pos (hT : CaTransLaws) {a b : CReal}
    (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    cLog (a * b) = cLog a + cLog b := by
  have h1 : cExp (cLog (a * b)) = cExp (cLog a + cLog b) := by
    rw [hT.cExp_cLog _ (cReal_mul_pos ha hb), hT.cExp_add, hT.cExp_cLog _ ha, hT.cExp_cLog _ hb]
  have h2 := congrArg cLog h1
  rwa [hT.cLog_cExp, hT.cLog_cExp] at h2

theorem CaTransLaws.caComplexLog_real_pos (hT : CaTransLaws) {a : CReal} (ha : (0 : CReal) < a) :
    caComplexLog (a, 0) = (cLog a, 0) := by
  unfold caComplexLog caComplexAbs caComplexArg; dsimp only
  simp only [ha, ↓reduceIte]
  have hdiv0 : (0 : CReal) / a = 0 := by rw [CReal.div_eq_mul_inv, CReal.zero_mul]
  rw [hdiv0, hT.cAtan_zero]
  have hnn : 0 ≤ a * a + (0 : CReal) * 0 := by have := CReal.sq_nonneg a; grind
  have hr : cSqrt (a * a + 0 * 0) = a :=
    CReal.eq_of_sq_eq (cSqrt_nonneg _) ha.1 (by rw [cSqrt_mul_self hnn]; grind)
  rw [hr]

theorem CaTransLaws.caComplexLog_real_neg (hT : CaTransLaws) {a : CReal} (ha : a < 0) :
    caComplexLog (a, 0) = (cLog (-a), cPi) := by
  unfold caComplexLog caComplexAbs caComplexArg; dsimp only
  have hnp : ¬ (0 : CReal) < a := fun h => by grind
  have h00 : (0 : CReal) ≤ 0 := CReal.le_refl 0
  simp only [hnp, ha, h00, ↓reduceIte]
  have hdiv0 : (0 : CReal) / a = 0 := by rw [CReal.div_eq_mul_inv, CReal.zero_mul]
  rw [hdiv0, hT.cAtan_zero, CReal.zero_add]
  have hnn : 0 ≤ a * a + (0 : CReal) * 0 := by have := CReal.sq_nonneg a; grind
  have hr : cSqrt (a * a + 0 * 0) = -a :=
    CReal.eq_of_sq_eq (cSqrt_nonneg _) (by grind) (by rw [cSqrt_mul_self hnn]; grind)
  rw [hr]

theorem CaTransLaws.caComplexLog_i (hT : CaTransLaws) :
    caComplexLog (0, 1) = (0, CReal.ofRat (1 / 2) * cPi) := by
  unfold caComplexLog caComplexAbs caComplexArg; dsimp only
  have h0 : ¬ (0 : CReal) < 0 := fun h => h.2 rfl
  have h1 : (0 : CReal) < 1 := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
  simp only [h0, h1, ↓reduceIte]
  have hr : cSqrt ((0 : CReal) * 0 + 1 * 1) = 1 :=
    CReal.eq_of_sq_eq (cSqrt_nonneg _) (by grind) (by rw [cSqrt_mul_self (by grind)]; grind)
  rw [hr, ← hT.cExp_zero, hT.cLog_cExp]

theorem CaTransLaws.caComplexLog_neg_i (hT : CaTransLaws) :
    caComplexLog (0, -1) = (0, -(CReal.ofRat (1 / 2) * cPi)) := by
  unfold caComplexLog caComplexAbs caComplexArg; dsimp only
  have h0 : ¬ (0 : CReal) < 0 := fun h => h.2 rfl
  have hn1 : ¬ (0 : CReal) < (-1 : CReal) := fun h => by
    have h1 : (0 : CReal) < CReal.ofRat (-1) := by
      rw [CReal.ofRat_neg, CReal.ofRat_one]; exact h
    have := (cReal_ofRat_lt_iff 0 (-1)).mp h1; grind
  have hm1 : (-1 : CReal) < 0 := by
    have h1 := (cReal_ofRat_lt_iff (-1) 0).mpr (by decide)
    rwa [CReal.ofRat_neg, CReal.ofRat_one, CReal.ofRat_zero] at h1
  simp only [h0, hn1, hm1, ↓reduceIte]
  have hr : cSqrt ((0 : CReal) * 0 + (-1) * (-1)) = 1 :=
    CReal.eq_of_sq_eq (cSqrt_nonneg _) (by grind) (by rw [cSqrt_mul_self (by grind)]; grind)
  rw [hr, ← hT.cExp_zero, hT.cLog_cExp]

/-- **Certified Log-Product Zero-Test Theorem (`caCheckLogLincomb_sound`):**
if `caComplexExp S = (1, 0)` and `|S.2| < 1` (`< 2π`), then `S = (0, 0)`!
Powers `ca_check_log_lincomb_zero_cand` (and all 6 `machin.c` `π` & `log 2` proofs)! -/
public theorem CaTransLaws.caCheckLogLincomb_sound (hT : CaTransLaws) {S : CComplex}
    (hexp : caComplexExp S = (1, 0))
    (him_lo : -(1 : CReal) < S.2) (him_hi : S.2 < 1) :
    S = (0, 0) := by
  have h1 : cExp S.1 * cCos S.2 = 1 := congrArg Prod.fst hexp
  have h2 : cExp S.1 * cSin S.2 = 0 := congrArg Prod.snd hexp
  have hexp_pos := hT.cExp_pos S.1
  have hsin0 : cSin S.2 = 0 := by grind
  have hcos_sq : cCos S.2 * cCos S.2 = 1 := by
    have := hT.cSin_sq_add_cCos_sq S.2; rw [hsin0] at this; grind
  have hy0 : S.2 = 0 := by
    apply Classical.byContradiction; intro hne
    have hlt_pi : S.2 < cPi := by have := hT.cPi_gt_three; grind
    have hgt_npi : -cPi < S.2 := by have := hT.cPi_gt_three; grind
    rcases CReal.le_total 0 S.2 with hge | hle
    · have hpos : (0 : CReal) < S.2 := ⟨hge, fun h => hne h.symm⟩
      exact (hT.cSin_pos_of_pos_lt_pi S.2 hpos hlt_pi).2 hsin0.symm
    · have hpos : (0 : CReal) < -S.2 := ⟨by grind, fun h => hne (by grind)⟩
      have hlt : -S.2 < cPi := by grind
      have hs := hT.cSin_pos_of_pos_lt_pi (-S.2) hpos hlt
      rw [hT.cSin_neg, hsin0] at hs; exact hs.2 (by grind)
  rw [hy0, hT.cCos_zero, CReal.mul_one] at h1
  have hx0 : S.1 = 0 := by
    have := congrArg cLog h1
    rw [hT.cLog_cExp, ← hT.cExp_zero, hT.cLog_cExp] at this
    exact this
  exact CComplex.ext hx0 hy0

/-- `caComplexExp (0, cPi * k) = ((-1)^k, 0)` (in fact `(1, 0)` if even, `(-1, 0)` if odd),
regardless of sign `±i` (`e^2 = -1`)! -/
public theorem CaTransLaws.caComplexExp_pm_i_pi_int (hT : CaTransLaws) {e : CComplex}
    (he : e = (0, 1) ∨ e = (0, -1)) (k : Int) :
    caComplexExp (CComplex.cMul (CReal.ofRat (k : Rat), 0) (CComplex.cMul e (cPi, 0))) =
      if k % 2 = 0 then (1, 0) else (-1, 0) := by
  have hbase : caComplexExp (CComplex.cMul e (cPi, 0)) = (-1, 0) := by
    rcases he with rfl | rfl
    · unfold caComplexExp CComplex.cMul; dsimp only
      have h0 : (0 : CReal) * cPi - 1 * 0 = 0 := by grind
      have h1 : (0 : CReal) * 0 + 1 * cPi = cPi := by grind
      rw [h0, h1, hT.cExp_zero, hT.cSin_cCos_pi.1, hT.cSin_cCos_pi.2]
      apply CComplex.ext <;> dsimp only <;> grind
    · unfold caComplexExp CComplex.cMul; dsimp only
      have h0 : (0 : CReal) * cPi - (-1) * 0 = 0 := by grind
      have h1 : (0 : CReal) * 0 + (-1) * cPi = -cPi := by grind
      rw [h0, h1, hT.cExp_zero, hT.cCos_neg, hT.cSin_neg, hT.cSin_cCos_pi.1, hT.cSin_cCos_pi.2]
      apply CComplex.ext <;> dsimp only <;> grind
  rw [hT.caComplexExp_mul_int, hbase]
  have hnat : ∀ n : Nat, caComplexPow ((-1 : CReal), (0 : CReal)) n =
      if n % 2 = 0 then (1, 0) else (-1, 0) := fun n => by
    induction n with
    | zero => simp [caComplexPow]
    | succ t iht =>
      simp only [caComplexPow, iht]
      by_cases hev : t % 2 = 0
      · have hodd : (t + 1) % 2 ≠ 0 := by omega
        simp only [hev, hodd, ↓reduceIte]
        apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
      · have hev' : (t + 1) % 2 = 0 := by omega
        simp only [hev, hev', ↓reduceIte]
        apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
  have hinv_neg1 : caComplexInv ((-1 : CReal), (0 : CReal)) = (-1, 0) := by
    rw [caComplexInv_eq]; unfold CComplex.cInv CComplex.normSq
    apply CComplex.ext <;> dsimp only <;> grind
  have hinv_1 : caComplexInv ((1 : CReal), (0 : CReal)) = (1, 0) := by
    rw [caComplexInv_eq]; unfold CComplex.cInv CComplex.normSq
    apply CComplex.ext <;> dsimp only <;> grind
  unfold caComplexZPow
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte, hnat]
    have hiff : k.toNat % 2 = 0 ↔ k % 2 = 0 := by omega
    simp only [hiff]
  · simp only [hk, ↓reduceIte, hnat]
    have hiff : (-k).toNat % 2 = 0 ↔ k % 2 = 0 := by omega
    by_cases hev : (-k).toNat % 2 = 0
    · have hk2 : k % 2 = 0 := hiff.mp hev
      simp only [hev, hk2, ↓reduceIte, hinv_1]
    · have hk2 : k % 2 ≠ 0 := fun h => hev (hiff.mpr h)
      simp only [hev, hk2, ↓reduceIte, hinv_neg1]

/-- Exact `atan(z) = log((1 + iz) / (1 - iz)) / (2i)` matching `ca_atan`. -/
public theorem caComplexAtan_eq_div_two_i (z : CComplex) :
    caComplexAtan z =
      caComplexDiv
        (caComplexLog (caComplexDiv (CComplex.cAdd (1, 0) (CComplex.cMul (0, 1) z))
                                    (CComplex.cSub (1, 0) (CComplex.cMul (0, 1) z))))
        (0, CReal.ofRat 2) := by
  have h2inz : ((0 : CReal), CReal.ofRat 2) ≠ (0, 0) := fun h => by
    have := (CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.snd h); grind
  rw [eq_comm, cComplex_cDiv_eq_iff h2inz]
  have hiz : CComplex.cMul (0, 1) z = (-z.2, z.1) := by
    apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
  rw [hiz]; unfold caComplexAtan; dsimp only
  apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind

/-- Exact `atanh(z) = log((1 + z) / (1 - z)) / 2` matching `ca_atanh`. -/
public theorem caComplexAtanh_eq_div_two (z : CComplex) :
    caComplexAtanh z =
      caComplexDiv
        (caComplexLog (caComplexDiv (CComplex.cAdd (1, 0) z) (CComplex.cSub (1, 0) z)))
        (CReal.ofRat 2, 0) := by
  have h2nz : (CReal.ofRat 2, (0 : CReal)) ≠ (0, 0) := fun h => by
    have := (CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.fst h); grind
  rw [eq_comm, cComplex_cDiv_eq_iff h2nz]
  unfold caComplexAtanh; dsimp only
  apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind

/-- `caComplexLog (caComplexExp y)` differs from `y` by `(0, 2π k)` for some `k : Int`! -/
public theorem CaTransLaws.caComplexLog_exp_exists_int (hT : CaTransLaws) (y : CComplex) :
    ∃ k : Int, caComplexLog (caComplexExp y) =
      CComplex.cAdd y (0, CReal.ofRat (k : Rat) * (CReal.ofRat 2 * cPi)) := by
  have hre : (caComplexLog (caComplexExp y)).1 = y.1 := by
    unfold caComplexLog caComplexExp caComplexAbs; dsimp only
    have hsq : (cExp y.1 * cCos y.2) * (cExp y.1 * cCos y.2) +
        (cExp y.1 * cSin y.2) * (cExp y.1 * cSin y.2) = cExp y.1 * cExp y.1 := by
      have h1 := hT.cSin_sq_add_cCos_sq y.2
      calc
        (cExp y.1 * cCos y.2) * (cExp y.1 * cCos y.2) +
            (cExp y.1 * cSin y.2) * (cExp y.1 * cSin y.2)
            = (cExp y.1 * cExp y.1) * (cSin y.2 * cSin y.2 + cCos y.2 * cCos y.2) := by grind
        _ = cExp y.1 * cExp y.1 := by rw [h1, CReal.mul_one]
    rw [hsq]
    have hsr : cSqrt (cExp y.1 * cExp y.1) = cExp y.1 :=
      CReal.eq_of_sq_eq (cSqrt_nonneg _) (hT.cExp_pos y.1).1 (cSqrt_mul_self (CReal.sq_nonneg _))
    rw [hsr, hT.cLog_cExp]
  let twoPi := CReal.ofRat 2 * cPi
  have htp_pos : (0 : CReal) < twoPi :=
    cReal_mul_pos ((cReal_ofRat_lt_iff 0 2).mpr (by decide)) hT.cPi_pos
  let δ := (caComplexLog (caComplexExp y)).2 - y.2
  have hexp_eq : caComplexExp (caComplexLog (caComplexExp y)) = caComplexExp y :=
    hT.caComplexExp_log (hT.caComplexExp_ne_zero y)
  have hcos_eq : cCos (caComplexLog (caComplexExp y)).2 = cCos y.2 := by
    have h1 := congrArg Prod.fst hexp_eq
    change cExp (caComplexLog (caComplexExp y)).1 * cCos (caComplexLog (caComplexExp y)).2 =
      cExp y.1 * cCos y.2 at h1
    rw [hre] at h1
    have hne : cExp y.1 ≠ 0 := (hT.cExp_pos y.1).2.symm; grind
  have hsin_eq : cSin (caComplexLog (caComplexExp y)).2 = cSin y.2 := by
    have h2 := congrArg Prod.snd hexp_eq
    change cExp (caComplexLog (caComplexExp y)).1 * cSin (caComplexLog (caComplexExp y)).2 =
      cExp y.1 * cSin y.2 at h2
    rw [hre] at h2
    have hne : cExp y.1 ≠ 0 := (hT.cExp_pos y.1).2.symm; grind
  have hδ_sc : cSin δ = 0 ∧ cCos δ = 1 := by
    have ha := hT.cSin_cCos_add (caComplexLog (caComplexExp y)).2 (-y.2)
    rw [← CReal.sub_eq_add_neg, hT.cSin_neg, hT.cCos_neg, hcos_eq, hsin_eq] at ha
    exact ⟨by grind, by have := hT.cSin_sq_add_cCos_sq y.2; grind⟩
  have hex_int : ∀ x : CReal, ∃ k : Int, CReal.ofRat (k : Rat) * twoPi ≤ x ∧
      x < CReal.ofRat ((k + 1 : Int) : Rat) * twoPi := fun x => by
    let q := x / twoPi
    have hex_nat : ∃ N : Nat, -(CReal.ofRat (N : Rat)) ≤ q ∧ q < CReal.ofRat (N : Rat) := by
      obtain ⟨u, hu⟩ := Quotient.exists_rep q
      have ht0 : twoPowInv 0 = 1 := by unfold twoPowInv; rw [Rat.div_def]; simp; grind
      have ht0_nn : (0 : Rat) ≤ twoPowInv 0 := by rw [ht0]; decide
      have hb : CReal.inBall q ⟨u.approx 0, twoPowInv 0, ht0_nn⟩ := by
        rw [← hu]
        exact CReal.inBall_of_approx u ⟨u.approx 0, twoPowInv 0, ht0_nn⟩
          fun n => by rw [Rat.add_comm]; exact u.regular n 0
      let B : Rat := (u.approx 0).abs + 1
      let N : Nat := B.num.natAbs + 2
      have hB_le : B ≤ ((B.num.natAbs + 1 : Nat) : Rat) := by
        have hden : (1 : Rat) ≤ (B.den : Rat) := Rat.natCast_le_natCast.mpr B.den_pos
        have hBn : B = (B.num : Rat) / (B.den : Rat) := by
          rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
        have hle1 : (B.num : Rat) ≤ (B.num.natAbs : Rat) := by
          rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr (by omega)
        have hposD : (0 : Rat) < (B.den : Rat) := Rat.natCast_pos.mpr B.den_pos
        rw [hBn, Rat.div_def]
        have hinv : (B.den : Rat)⁻¹ ≤ 1 := by
          have := Rat.mul_le_mul_of_nonneg_right hden (Rat.le_of_lt (Rat.inv_pos.mpr hposD))
          rw [Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt hposD)] at this; exact this
        have hnn : (0 : Rat) ≤ (B.num.natAbs : Rat) := Rat.natCast_nonneg
        have h1 : (B.num : Rat) * (B.den : Rat)⁻¹ ≤ (B.num.natAbs : Rat) * (B.den : Rat)⁻¹ :=
          Rat.mul_le_mul_of_nonneg_right hle1 (Rat.le_of_lt (Rat.inv_pos.mpr hposD))
        have h2 : (B.num.natAbs : Rat) * (B.den : Rat)⁻¹ ≤ (B.num.natAbs : Rat) * 1 :=
          Rat.mul_le_mul_of_nonneg_left hinv hnn
        rw [Rat.mul_one] at h2
        rw [Rat.natCast_add]; grind
      have hB_ltN : B < (N : Rat) := by
        have h1 : ((B.num.natAbs + 1 : Nat) : Rat) < (N : Rat) :=
          Rat.natCast_lt_natCast.mpr (by dsimp only [N]; omega)
        grind
      have h1 : -(N : Rat) ≤ u.approx 0 - twoPowInv 0 := by
        rw [ht0]; dsimp only [B] at hB_ltN; unfold Rat.abs at hB_ltN; split at hB_ltN <;> grind
      have h2 : u.approx 0 + twoPowInv 0 < (N : Rat) := by
        rw [ht0]; dsimp only [B] at hB_ltN; unfold Rat.abs at hB_ltN; split at hB_ltN <;> grind
      refine ⟨N, ?_, ?_⟩
      · rw [← CReal.ofRat_neg]
        exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h1) hb.1
      · have hlt := (cReal_ofRat_lt_iff _ _).mpr h2
        exact ⟨CReal.le_trans hb.2 hlt.1, fun heq => hlt.2 (CReal.le_antisymm hlt.1 (heq ▸ hb.2))⟩
    obtain ⟨N, hlo, hhi⟩ := hex_nat
    have hstep : ∀ (a : Int) (d : Nat), CReal.ofRat (a : Rat) ≤ q →
        ¬ CReal.ofRat ((a + d : Int) : Rat) ≤ q →
        ∃ k : Int, CReal.ofRat (k : Rat) ≤ q ∧ q < CReal.ofRat ((k + 1 : Int) : Rat) := by
      intro a d
      induction d with
      | zero => intro h1 h2; exact absurd (by simpa using h1) h2
      | succ t iht =>
        intro h1 h2
        by_cases hm : CReal.ofRat ((a + t : Int) : Rat) ≤ q
        · refine ⟨a + t, hm, ?_⟩
          have hnot : ¬ CReal.ofRat (((a + t) + 1 : Int) : Rat) ≤ q := by
            simpa [Int.add_assoc] using h2
          rcases CReal.le_total q (CReal.ofRat (((a + t) + 1 : Int) : Rat)) with hle' | hge'
          · exact ⟨hle', fun heq => hnot (heq ▸ CReal.le_refl _)⟩
          · exact absurd hge' hnot
        · exact iht h1 hm
    have hlo' : CReal.ofRat ((-(N : Int)) : Rat) ≤ q := by
      simpa [Rat.intCast_neg, Rat.intCast_natCast, CReal.ofRat_neg] using hlo
    have hhi' : ¬ CReal.ofRat (((-(N : Int) + ((2 * N : Nat) : Int)) : Int) : Rat) ≤ q := by
      have heq : ((-(N : Int) + ((2 * N : Nat) : Int)) : Int) = (N : Int) := by omega
      rw [heq, Rat.intCast_natCast]
      intro hge; exact hhi.2 (CReal.le_antisymm hhi.1 hge)
    obtain ⟨k, hk1, hk2⟩ := hstep (-(N : Int)) (2 * N) hlo' hhi'
    refine ⟨k, ?_, ?_⟩
    · have hm := CReal.mul_le_mul_of_nonneg_right hk1 htp_pos.1
      have hcancel : q * twoPi = x := by
        dsimp only [q]; rw [CReal.div_eq_mul_inv, CReal.mul_assoc,
          CReal.mul_comm twoPi⁻¹, CReal.mul_inv_cancel htp_pos.2.symm, CReal.mul_one]
      rwa [hcancel] at hm
    · have hm := CReal.mul_le_mul_of_nonneg_right hk2.1 htp_pos.1
      have hcancel : q * twoPi = x := by
        dsimp only [q]; rw [CReal.div_eq_mul_inv, CReal.mul_assoc,
          CReal.mul_comm twoPi⁻¹, CReal.mul_inv_cancel htp_pos.2.symm, CReal.mul_one]
      rw [hcancel] at hm
      refine ⟨hm, fun heq => hk2.2 ?_⟩
      have hne : twoPi ≠ 0 := htp_pos.2.symm
      dsimp only [q]; rw [heq, CReal.div_eq_mul_inv, CReal.mul_assoc,
        CReal.mul_inv_cancel hne, CReal.mul_one]
  obtain ⟨k, hk_lo, hk_hi⟩ := hex_int δ
  let r := δ - CReal.ofRat (k : Rat) * twoPi
  have hr_ge : 0 ≤ r := by dsimp only [r]; grind
  have hr_lt : r < twoPi := by
    dsimp only [r]; rw [Rat.intCast_add, Rat.intCast_one, CReal.ofRat_add, CReal.ofRat_one] at hk_hi
    grind
  have h2pik : cSin (CReal.ofRat (k : Rat) * twoPi) = 0 ∧
      cCos (CReal.ofRat (k : Rat) * twoPi) = 1 := by
    have hnat : ∀ n : Nat, cSin (CReal.ofRat (n : Rat) * twoPi) = 0 ∧
        cCos (CReal.ofRat (n : Rat) * twoPi) = 1 := fun n => by
      induction n with
      | zero =>
        rw [show ((0 : Nat) : Rat) = 0 from rfl, CReal.ofRat_zero, CReal.zero_mul,
          hT.cSin_zero, hT.cCos_zero]
        exact ⟨rfl, rfl⟩
      | succ t iht =>
        rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, CReal.ofRat_add, CReal.ofRat_one,
          CReal.add_mul, CReal.one_mul]
        have ha := hT.cSin_cCos_add (CReal.ofRat (t : Rat) * twoPi) twoPi
        rw [iht.1, iht.2, hT.cSin_cCos_two_pi.1, hT.cSin_cCos_two_pi.2] at ha
        exact ⟨by grind, by grind⟩
    by_cases hk0 : 0 ≤ k
    · have he : k = (k.toNat : Int) := by omega
      rw [he, Rat.intCast_natCast]; exact hnat k.toNat
    · have he : k = -((-k).toNat : Int) := by omega
      rw [he, Rat.intCast_neg, Rat.intCast_natCast, CReal.ofRat_neg, CReal.neg_mul,
        hT.cSin_neg, hT.cCos_neg, (hnat (-k).toNat).1, (hnat (-k).toNat).2]
      exact ⟨by grind, rfl⟩
  have hr_sc : cSin r = 0 ∧ cCos r = 1 := by
    dsimp only [r]
    have ha := hT.cSin_cCos_add δ (-(CReal.ofRat (k : Rat) * twoPi))
    rw [← CReal.sub_eq_add_neg, hT.cSin_neg, hT.cCos_neg, hδ_sc.1, hδ_sc.2,
      h2pik.1, h2pik.2] at ha
    exact ⟨by grind, by grind⟩
  have hr0 : r = 0 := by
    apply Classical.byContradiction; intro hne
    have hr_pos : (0 : CReal) < r := ⟨hr_ge, fun h => hne h.symm⟩
    have hhalf_pos : (0 : CReal) < CReal.ofRat (1 / 2) * r :=
      cReal_mul_pos ((cReal_ofRat_lt_iff 0 (1 / 2)).mpr (by grind)) hr_pos
    have hhalf_lt : CReal.ofRat (1 / 2) * r < cPi := by
      have h2half : CReal.ofRat (1 / 2) * twoPi = cPi := by
        dsimp only [twoPi]; rw [← CReal.mul_assoc, ← CReal.ofRat_mul,
          show (1 / 2 : Rat) * 2 = 1 by grind, CReal.ofRat_one, CReal.one_mul]
      have hnn : (0 : CReal) ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff 0 _).mpr (by grind)
      have hm := CReal.mul_le_mul_of_nonneg_left hr_lt.1 hnn
      rw [h2half] at hm
      refine ⟨hm, fun heq => hr_lt.2 ?_⟩
      have h2 := congrArg (fun u => CReal.ofRat 2 * u) heq
      rw [← CReal.mul_assoc, ← CReal.ofRat_mul, show (2 : Rat) * (1 / 2) = 1 by grind,
        CReal.ofRat_one, CReal.one_mul] at h2
      exact h2
    have hsin_half := hT.cSin_pos_of_pos_lt_pi _ hhalf_pos hhalf_lt
    have hdbl := (hT.cSin_cCos_add (CReal.ofRat (1 / 2) * r) (CReal.ofRat (1 / 2) * r)).2
    rw [show CReal.ofRat (1 / 2) * r + CReal.ofRat (1 / 2) * r = r by grind, hr_sc.2] at hdbl
    have hsq1 := hT.cSin_sq_add_cCos_sq (CReal.ofRat (1 / 2) * r)
    have hs0 : cSin (CReal.ofRat (1 / 2) * r) * cSin (CReal.ofRat (1 / 2) * r) = 0 := by grind
    have : cSin (CReal.ofRat (1 / 2) * r) = 0 := by grind
    exact hsin_half.2 this.symm
  refine ⟨k, ?_⟩
  apply CComplex.ext
  · change (caComplexLog (caComplexExp y)).1 = y.1 + 0; rw [hre, CReal.add_zero]
  · change (caComplexLog (caComplexExp y)).2 = y.2 + CReal.ofRat (k : Rat) * twoPi
    dsimp only [r, δ] at hr0; grind

/-! ## 7. `CaPoly` & `CaMat` Exact Complex Algebra -/

/-- Exact complex evaluation of a `List CComplex` polynomial (Horner). -/
@[expose] public def evalCPoly (p : List CComplex) (z : CComplex) : CComplex :=
  match p with
  | [] => (0, 0)
  | c :: cs => CComplex.cAdd c (CComplex.cMul z (evalCPoly cs z))

/-- Strip trailing `(0, 0)` entries (matches `ca_poly_normalise` semantically). -/
public theorem evalCPoly_append_zeros (p : List CComplex) (k : Nat) (z : CComplex) :
    evalCPoly (p ++ List.replicate k (0, 0)) z = evalCPoly p z := by
  induction p with
  | nil =>
    simp only [List.nil_append, evalCPoly]
    induction k with
    | zero => rfl
    | succ t iht =>
      simp only [List.replicate_succ, evalCPoly, iht]
      change (0 : CComplex) + z * 0 = 0; grind
  | cons c cs ih =>
    simp only [List.cons_append, evalCPoly, ih]

/-- Horner evaluation from top coefficient down equals `evalCPoly` (matches `ca_poly_evaluate`). -/
public theorem evalCPoly_horner_down (p : List CComplex) (z : CComplex) :
    p.reverse.foldl (fun acc c => CComplex.cAdd (CComplex.cMul acc z) c) (0, 0) =
      evalCPoly p z := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      evalCPoly, ih]
    change evalCPoly cs z * z + c = c + z * evalCPoly cs z; grind

/-- Schoolbook convolution product of complex polynomials (matches `ca_poly_mul`). -/
@[expose] public def cPolyMul (a b : List CComplex) : List CComplex :=
  if a.isEmpty || b.isEmpty then []
  else
    List.ofFn fun k : Fin (a.length + b.length - 1) =>
      cSum (fun i =>
        if i ≤ k.1 ∧ k.1 - i < b.length then
          CComplex.cMul (a.getD i (0, 0)) (b.getD (k.1 - i) (0, 0))
        else (0, 0)) a.length

/-- `evalCPoly` as `cSum` over coefficients. -/
public theorem evalCPoly_eq_cSum (p : List CComplex) (z : CComplex) :
    evalCPoly p z =
      cSum (fun i => CComplex.cMul (p.getD i (0, 0)) (caComplexPow z i)) p.length := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalCPoly, List.length_cons, ih]
    rw [cComplex_cMul_eq, cSum_mul_left]
    have hshift : ∀ (f : Nat → CComplex) (k : Nat),
        CComplex.cAdd (f 0) (cSum (fun j => f (j + 1)) k) = cSum f (k + 1) := fun f k => by
      induction k with
      | zero => simp only [cSum]; change f 0 + 0 = 0 + f 0; grind
      | succ t iht =>
        change f 0 + (cSum (fun j => f (j + 1)) t + f (t + 1)) = cSum f (t + 1) + f (t + 1)
        rw [← iht]; grind
    rw [← hshift (fun i => CComplex.cMul ((c :: cs).getD i (0, 0)) (caComplexPow z i)) cs.length]
    congr 1
    · exact (cMul_one_pair c).symm
    · apply cSum_congr; intro j _
      simp only [List.getD_cons_succ, caComplexPow]
      change z * (cs.getD j (0, 0) * caComplexPow z j) = cs.getD j (0, 0) * (caComplexPow z j * z)
      grind

/-- Exact schoolbook polynomial product:
`evalCPoly (cPolyMul a b) z = evalCPoly a z * evalCPoly b z`! -/
public theorem evalCPoly_mul (a b : List CComplex) (z : CComplex) :
    evalCPoly (cPolyMul a b) z = CComplex.cMul (evalCPoly a z) (evalCPoly b z) := by
  cases a with
  | nil => simp [cPolyMul, evalCPoly]; exact (CComplex.zero_cMul _).symm
  | cons a0 as =>
    cases b with
    | nil => simp [cPolyMul, evalCPoly]; exact (CComplex.cMul_zero _).symm
    | cons b0 bs =>
      let A := a0 :: as
      let B := b0 :: bs
      rw [evalCPoly_eq_cSum, evalCPoly_eq_cSum, evalCPoly_eq_cSum]
      have hmul_def : cPolyMul A B = List.ofFn fun k : Fin (A.length + B.length - 1) =>
          cSum (fun i =>
            if i ≤ k.1 ∧ k.1 - i < B.length then
              CComplex.cMul (A.getD i (0, 0)) (B.getD (k.1 - i) (0, 0))
            else (0, 0)) A.length := rfl
      change cSum (fun i => CComplex.cMul ((cPolyMul A B).getD i (0, 0)) (caComplexPow z i))
          (cPolyMul A B).length = _
      rw [hmul_def, List.length_ofFn]
      have hlen : A.length + B.length - 1 = as.length + bs.length + 1 := by
        simp [A, B]; omega
      -- Swap `k` and `i` sums
      have hcon1 : cSum (fun k =>
            CComplex.cMul ((List.ofFn fun k' : Fin (A.length + B.length - 1) =>
              cSum (fun i => if i ≤ k'.1 ∧ k'.1 - i < B.length then
                CComplex.cMul (A.getD i (0, 0)) (B.getD (k'.1 - i) (0, 0)) else (0, 0))
              A.length).getD k (0, 0)) (caComplexPow z k)) (A.length + B.length - 1) =
          cSum (fun k => cSum (fun i =>
            if i ≤ k ∧ k - i < B.length then
              (A.getD i (0, 0) * caComplexPow z i) *
                (B.getD (k - i) (0, 0) * caComplexPow z (k - i))
            else 0) A.length) (A.length + B.length - 1) := by
        apply cSum_congr; intro k hk
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk, ↓reduceDIte,
          Option.getD_some, cComplex_cMul_eq, cSum_mul_right]
        apply cSum_congr; intro i _
        by_cases hc : i ≤ k ∧ k - i < B.length
        · simp only [hc]
          have hki : i + (k - i) = k := by omega
          have hp := caComplexPow_add z i (k - i); rw [hki] at hp
          rw [hp]; change (A.getD i (0, 0) * B.getD (k - i) (0, 0)) *
            (caComplexPow z i * caComplexPow z (k - i)) = _; grind
        · simp only [hc, ↓reduceIte]; change (0 : CComplex) * caComplexPow z k = 0; grind
      rw [hcon1, cSum_swap]
      have hcon2 : cSum (fun i => cSum (fun k =>
            if i ≤ k ∧ k - i < B.length then
              (A.getD i (0, 0) * caComplexPow z i) *
                (B.getD (k - i) (0, 0) * caComplexPow z (k - i))
            else 0) (A.length + B.length - 1)) A.length =
          cSum (fun i => (A.getD i (0, 0) * caComplexPow z i) *
            cSum (fun j => B.getD j (0, 0) * caComplexPow z j) B.length) A.length := by
        apply cSum_congr; intro i hi
        rw [cSum_mul_left]
        have hshift_zero : ∀ (M : Nat) (f : Nat → CComplex),
            i + B.length ≤ M →
            cSum (fun k => if i ≤ k ∧ k - i < B.length then f (k - i) else 0) M =
              cSum f B.length := by
          intro M f hM
          induction M with
          | zero => have hB0 : B.length = 0 := by omega
                    rw [hB0]; rfl
          | succ m ihm =>
            by_cases hm : i + B.length ≤ m
            · simp only [cSum, ihm hm]
              have hno : ¬ (i ≤ m ∧ m - i < B.length) := by omega
              simp only [hno, ↓reduceIte]; grind
            · have hm_eq : m + 1 = i + B.length := by omega
              clear hm hM ihm
              have hgen : ∀ (L : Nat),
                  cSum (fun k => if i ≤ k ∧ k - i < L then f (k - i) else 0) (i + L) =
                    cSum f L := by
                intro L
                induction L with
                | zero =>
                  rw [Nat.add_zero]
                  have hz : ∀ n,
                      cSum (fun k => if i ≤ k ∧ k - i < 0 then f (k - i) else 0) n = 0 := by
                    intro n; induction n with
                    | zero => rfl
                    | succ s ihs =>
                      simp only [cSum, ihs]; have : ¬ (i ≤ s ∧ s - i < 0) := by omega
                      simp only [this, ↓reduceIte]; grind
                  exact hz i
                | succ l ihl =>
                  rw [show i + (l + 1) = (i + l) + 1 by omega]
                  simp only [cSum]
                  have hlast : i ≤ i + l ∧ (i + l) - i < l + 1 := by omega
                  have hite :
                      (if i ≤ i + l ∧ (i + l) - i < l + 1 then f ((i + l) - i) else 0) = f l := by
                    rw [ite_eq_left_iff.mpr (fun h => absurd hlast h), Nat.add_sub_cancel_left]
                  rw [hite]
                  congr 1
                  rw [← ihl]; apply cSum_congr; intro k hk
                  have hiff : (i ≤ k ∧ k - i < l + 1) ↔ (i ≤ k ∧ k - i < l) := by omega
                  simp only [hiff]
              rw [hm_eq]; exact hgen B.length
        exact hshift_zero (A.length + B.length - 1)
          (fun j => (A.getD i (0, 0) * caComplexPow z i) * (B.getD j (0, 0) * caComplexPow z j))
          (by omega)
      rw [hcon2, ← cSum_mul_right]; rfl

/-- Exact product `∏_{r ∈ roots} (z - r)` (matches `ca_poly_set_roots`!). -/
@[expose] public def cPolyRootProd (roots : List CComplex) (z : CComplex) : CComplex :=
  roots.foldl (fun acc r => CComplex.cMul acc (CComplex.cSub z r)) (1, 0)

public theorem evalCPoly_linear_root (r z : CComplex) :
    evalCPoly [CComplex.cNeg r, (1, 0)] z = CComplex.cSub z r := by
  simp only [evalCPoly]
  apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul, CComplex.cSub, CComplex.cNeg] <;>
    grind

/-- **Exact `DFT⁻¹ · DFT = I_N` Theorem (`dft_mat_mul_identity`):**
for any `N ≥ 1`, multiplying the scaled inverse DFT matrix `(1/N) ζ_N^{i k}` by the forward
unscaled DFT matrix `ζ_N^{-k j}` (where `ζ_N = caComplexExp (0, 2π / N)`) yields the exact
`N × N` identity matrix `δ_{i,j}`! -/
public theorem CaTransLaws.dft_mat_mul_identity (hT : CaTransLaws) {N : Nat} (hN : 1 ≤ N)
    {i j : Nat} (hi : i < N) (hj : j < N) :
    let ζ := caComplexExp (0, CReal.ofRat (2 / (N : Rat)) * cPi)
    cSum (fun k =>
      CComplex.cMul
        (caComplexDiv (caComplexPow ζ ((i * k) % N)) (CReal.ofRat (N : Rat), 0))
        (caComplexPow ζ (if (k * j) % N = 0 then 0 else N - (k * j) % N))) N =
    if i = j then (1, 0) else (0, 0) := by
  intro ζ
  have hNp : (0 : Rat) < (N : Rat) := Rat.natCast_pos.mpr hN
  have hNnz : (CReal.ofRat (N : Rat), (0 : CReal)) ≠ (0, 0) := fun h => by
    have := (CReal.ofRat_inj (p := (N : Rat)) (q := 0)).mp (congrArg Prod.fst h)
    exact Rat.ne_of_gt hNp this
  have hζ_powN : caComplexPow ζ N = (1, 0) := by
    rw [← hT.caComplexExp_mul_nat]
    have heq : CComplex.cMul (CReal.ofRat (N : Rat), 0) (0, CReal.ofRat (2 / (N : Rat)) * cPi) =
        (0, CReal.ofRat 2 * cPi) := by
      apply CComplex.ext <;> dsimp only [CComplex.cMul]
      · grind
      · have hq : (N : Rat) * (2 / (N : Rat)) = 2 := by
          rw [Rat.div_def]; have := Rat.ne_of_gt hNp; grind
        calc
          CReal.ofRat (N : Rat) * (CReal.ofRat (2 / (N : Rat)) * cPi) + 0 * 0
              = (CReal.ofRat (N : Rat) * CReal.ofRat (2 / (N : Rat))) * cPi := by grind
          _ = CReal.ofRat ((N : Rat) * (2 / (N : Rat))) * cPi := by rw [CReal.ofRat_mul]
          _ = CReal.ofRat 2 * cPi := by rw [hq]
    rw [heq]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, hT.cSin_cCos_two_pi.1, hT.cSin_cCos_two_pi.2]
    apply CComplex.ext <;> dsimp only <;> grind
  have hζ_mod : ∀ a : Nat, caComplexPow ζ (a % N) = caComplexPow ζ a := fun a => by
    have hdiv : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
    have hmulN : ∀ q : Nat, caComplexPow ζ (N * q) = (1, 0) := fun q => by
      induction q with
      | zero => rfl
      | succ t iht =>
        rw [Nat.mul_succ, caComplexPow_add, iht, hζ_powN, one_cMul_pair]
    conv => rhs; rw [hdiv]
    rw [caComplexPow_add, hmulN, one_cMul_pair]
  have hζ_neg : ∀ b : Nat,
      caComplexPow ζ (if b % N = 0 then 0 else N - b % N) = caComplexInv (caComplexPow ζ b) := by
    intro b
    have hbnz := caComplexPow_ne_zero
      (hT.caComplexExp_ne_zero (0, CReal.ofRat (2 / (N : Rat)) * cPi)) b
    have hprod : CComplex.cMul (caComplexPow ζ (if b % N = 0 then 0 else N - b % N))
        (caComplexPow ζ b) = (1, 0) := by
      rw [← hζ_mod b, ← caComplexPow_add]
      by_cases h0 : b % N = 0
      · simp [h0, caComplexPow]
      · have hlt : b % N < N := Nat.mod_lt b hN
        simp only [h0, ↓reduceIte, show N - b % N + b % N = N by omega, hζ_powN]
    have h := CComplex.cMul_assoc (caComplexPow ζ (if b % N = 0 then 0 else N - b % N))
      (caComplexPow ζ b) (caComplexInv (caComplexPow ζ b))
    rw [cComplex_mul_cInv_self hbnz, cMul_one_pair, hprod, one_cMul_pair] at h
    exact h.symm
  -- Rewrite each summand using `ζ^{i*k} * ζ^{-k*j} = (ζ^{(i + N - j) % N})^k`
  let d : Nat := if j ≤ i then i - j else N + i - j
  have hd_lt : d < N := by dsimp only [d]; split <;> omega
  have hterm : ∀ k : Nat,
      CComplex.cMul (caComplexPow ζ ((i * k) % N))
        (caComplexPow ζ (if (k * j) % N = 0 then 0 else N - (k * j) % N)) =
      caComplexPow (caComplexPow ζ d) k := by
    intro k
    rw [hζ_mod (i * k), hζ_neg (k * j)]
    have hpow_mul : ∀ a b : Nat, caComplexPow (caComplexPow ζ a) b = caComplexPow ζ (a * b) := by
      intro a b; induction b with
      | zero => simp [caComplexPow]
      | succ t iht => rw [Nat.mul_succ, caComplexPow, iht, caComplexPow_add]
    rw [hpow_mul]
    have hbnz := caComplexPow_ne_zero
      (hT.caComplexExp_ne_zero (0, CReal.ofRat (2 / (N : Rat)) * cPi)) (k * j)
    have hcheck : CComplex.cMul (caComplexPow ζ (d * k)) (caComplexPow ζ (k * j)) =
        caComplexPow ζ (i * k) := by
      rw [← caComplexPow_add, ← hζ_mod (d * k + k * j), ← hζ_mod (i * k)]
      congr 1
      dsimp only [d]
      by_cases hji : j ≤ i
      · simp only [hji, ↓reduceIte]
        have : (i - j) * k + k * j = i * k := by
          rw [Nat.mul_comm k j, ← Nat.add_mul, Nat.sub_add_cancel hji]
        rw [this]
      · simp only [hji, ↓reduceIte]
        have : (N + i - j) * k + k * j = N * k + i * k := by
          rw [Nat.mul_comm k j, ← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.add_mul]
        rw [this, Nat.mul_add_mod]
    have h := congrArg (fun u => CComplex.cMul u (caComplexInv (caComplexPow ζ (k * j)))) hcheck
    rw [CComplex.cMul_assoc, cComplex_mul_cInv_self hbnz, cMul_one_pair] at h
    exact h.symm
  -- Factor out `1 / N`
  have hfac : cSum (fun k =>
      CComplex.cMul
        (caComplexDiv (caComplexPow ζ ((i * k) % N)) (CReal.ofRat (N : Rat), 0))
        (caComplexPow ζ (if (k * j) % N = 0 then 0 else N - (k * j) % N))) N =
      caComplexDiv (cSum (fun k => caComplexPow (caComplexPow ζ d) k) N)
        (CReal.ofRat (N : Rat), 0) := by
    rw [eq_comm, cComplex_cDiv_eq_iff hNnz, cComplex_cMul_eq, cSum_mul_right]
    apply cSum_congr; intro k _
    rw [← hterm k]
    have h1 : caComplexDiv (caComplexPow ζ ((i * k) % N)) (CReal.ofRat (N : Rat), 0) *
        (CReal.ofRat (N : Rat), 0) = caComplexPow ζ ((i * k) % N) :=
      cComplex_cDiv_mul_cancel hNnz (z := caComplexPow ζ ((i * k) % N))
    let qk := caComplexDiv (caComplexPow ζ ((i * k) % N)) (CReal.ofRat (N : Rat), 0)
    let fk := caComplexPow ζ (if (k * j) % N = 0 then 0 else N - (k * j) % N)
    let nC : CComplex := (CReal.ofRat (N : Rat), 0)
    change caComplexPow ζ ((i * k) % N) * fk = (qk * fk) * nC
    rw [← h1]
    change (qk * nC) * fk = (qk * fk) * nC
    grind
  rw [hfac]
  by_cases hij : i = j
  · subst hij
    have hd0 : d = 0 := by simp [d]
    simp only [↓reduceIte, hd0, caComplexPow]
    have hones : ∀ m : Nat, cSum (fun _ => ((1 : CReal), (0 : CReal))) m =
        (CReal.ofRat (m : Rat), 0) := fun m => by
      induction m with
      | zero => rfl
      | succ t iht =>
        simp only [cSum, iht]; apply CComplex.ext
        · change CReal.ofRat (t : Rat) + 1 = CReal.ofRat ((t + 1 : Nat) : Rat)
          rw [Rat.natCast_add, CReal.ofRat_add]; rfl
        · change (0 : CReal) + 0 = 0; grind
    have h1pow : ∀ k : Nat, caComplexPow (1, 0) k = (1, 0) := fun k => by
      induction k with
      | zero => rfl
      | succ t iht => simp only [caComplexPow, iht, one_cMul_pair]
    have hcon : cSum (fun k => caComplexPow (1, 0) k) N = (CReal.ofRat (N : Rat), 0) := by
      rw [cSum_congr (fun k _ => h1pow k), hones N]
    rw [hcon, cComplex_cDiv_eq_iff hNnz, one_cMul_pair]
  · simp only [hij, ↓reduceIte]
    have hd_pos : 0 < d := by dsimp only [d]; split <;> omega
    have hgeom_mul : ∀ (w : CComplex) (m : Nat),
        (CComplex.one - w) * cSum (fun k => caComplexPow w k) m =
          CComplex.one - caComplexPow w m := fun w m => by
      induction m with
      | zero => simp only [cSum, caComplexPow]; change ((1 : CComplex) - w) * 0 = 1 - 1; grind
      | succ t iht =>
        simp only [cSum, caComplexPow]
        have hstep : (CComplex.one - w) * (cSum (fun k => caComplexPow w k) t + caComplexPow w t) =
            (CComplex.one - w) * cSum (fun k => caComplexPow w k) t +
            (CComplex.one - w) * caComplexPow w t := by grind
        rw [hstep, iht]; change (1 - caComplexPow w t) + (1 - w) * caComplexPow w t =
          1 - caComplexPow w t * w; grind
    have hpow_eq1 : caComplexPow (caComplexPow ζ d) N = CComplex.one := by
      have hpow_mul : ∀ a b : Nat, caComplexPow (caComplexPow ζ a) b = caComplexPow ζ (a * b) := by
        intro a b; induction b with
        | zero => simp [caComplexPow]
        | succ t iht => rw [Nat.mul_succ, caComplexPow, iht, caComplexPow_add]
      rw [hpow_mul, Nat.mul_comm, ← hpow_mul, hζ_powN]
      have h1pow : ∀ k : Nat, caComplexPow (1, 0) k = (1, 0) := fun k => by
        induction k with
        | zero => rfl
        | succ t iht => simp only [caComplexPow, iht, one_cMul_pair]
      exact h1pow d
    have hne1 : caComplexPow ζ d ≠ CComplex.one := by
      intro heq
      rw [← hT.caComplexExp_mul_nat] at heq
      have harg : CComplex.cMul (CReal.ofRat (d : Rat), 0) (0, CReal.ofRat (2 / (N : Rat)) * cPi) =
          (0, CReal.ofRat (2 * (d : Rat) / (N : Rat)) * cPi) := by
        apply CComplex.ext <;> dsimp only [CComplex.cMul]
        · grind
        · rw [← CReal.mul_assoc, ← CReal.ofRat_mul, CReal.zero_mul, CReal.add_zero]
          congr 2; rw [Rat.div_def, Rat.div_def]; grind
      rw [harg] at heq
      have hcos1 : cCos (CReal.ofRat (2 * (d : Rat) / (N : Rat)) * cPi) = 1 := by
        have := congrArg Prod.fst heq
        unfold caComplexExp at this; dsimp only at this
        rw [hT.cExp_zero, CReal.one_mul] at this; exact this
      let θ := CReal.ofRat ((d : Rat) / (N : Rat)) * cPi
      have hθ_pos : (0 : CReal) < θ := by
        have hdn : (0 : Rat) < (d : Rat) / (N : Rat) := by
          rw [Rat.div_def]
          exact Rat.mul_pos (Rat.natCast_pos.mpr hd_pos) (Rat.inv_pos.mpr hNp)
        exact cReal_mul_pos ((cReal_ofRat_lt_iff 0 _).mpr hdn) hT.cPi_pos
      have hθ_lt : θ < cPi := by
        have hdn : (d : Rat) / (N : Rat) < 1 := by
          rw [Rat.div_lt_iff hNp, Rat.one_mul]; exact Rat.natCast_lt_natCast.mpr hd_lt
        have hlt := (cReal_ofRat_lt_iff _ 1).mpr hdn
        have hm := CReal.mul_le_mul_of_nonneg_right hlt.1 hT.cPi_pos.1
        rw [CReal.ofRat_one, CReal.one_mul] at hm
        refine ⟨hm, fun h => hlt.2 ?_⟩
        have hne : cPi ≠ 0 := hT.cPi_pos.2.symm
        dsimp only [θ] at h; rw [CReal.ofRat_one]; grind
      have hsin_pos := hT.cSin_pos_of_pos_lt_pi θ hθ_pos hθ_lt
      have hdbl := (hT.cSin_cCos_add θ θ).2
      have h2θ : θ + θ = CReal.ofRat (2 * (d : Rat) / (N : Rat)) * cPi := by
        dsimp only [θ]; rw [← CReal.add_mul, ← CReal.ofRat_add]
        congr 2; rw [Rat.div_def, Rat.div_def]; grind
      rw [h2θ, hcos1] at hdbl
      have hsq1 := hT.cSin_sq_add_cCos_sq θ
      have hs0 : cSin θ * cSin θ = 0 := by grind
      exact hsin_pos.2 (by grind)
    have hsum0 : cSum (fun k => caComplexPow (caComplexPow ζ d) k) N = (0, 0) := by
      have hm := hgeom_mul (caComplexPow ζ d) N
      rw [hpow_eq1] at hm
      have h0 : CComplex.one - CComplex.one = (0, 0) := by
        change (1 : CComplex) - 1 = 0; grind
      rw [h0] at hm
      rcases CComplex.cMul_eq_zero_iff.mp hm with h1 | h2
      · exfalso; apply hne1
        apply CComplex.ext
        · have := congrArg Prod.fst h1; change (1 : CReal) - (caComplexPow ζ d).1 = 0 at this; grind
        · have := congrArg Prod.snd h1; change (0 : CReal) - (caComplexPow ζ d).2 = 0 at this; grind
      · exact h2
    rw [hsum0]
    exact cComplex_cDiv_zero_left _

#assert_std3 qqbarQSep_eq_of_overlaps
#assert_std3 caQqbarRefine_step_contains
#assert_std3 vieta_complete_homog_vanishes
#assert_std3 CaTransLaws.caCheckLogLincomb_sound
#assert_std3 CaTransLaws.dft_mat_mul_identity

end

end LeanQbe.T.Examples.Flint.Proofs
