/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Groebner
public import LeanQbe.T.Examples.Flint.Src.Groebner
public import LeanQbe.T.Examples.Flint.Spec.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerModule
import LeanQbe.T.Examples.Flint.Proofs.GroebnerMath
import LeanQbe.T.Examples.Flint.Proofs.GroebnerBuchbergerMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Algebraic-Geometry & Exact B-Rep SSI Verification Bridge (`Flint/Proofs/GroebnerBRepBridge.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) B-Rep Subset B algebraic geometry and exact surface-surface
intersection (SSI) verification bridge over the closed `94`-function `flintGroebnerUnit`:

1. **Real-space polynomial evaluation (`ℝ^n` and `ℝ³`):**
   - `realEnvN`, `realEnv3`, `evalMpolyRN`, `evalMpolyR3`
   - Imaginary-part vanishing (`evalMpolyC_realEnvN_imag_zero`) and zero-locus equivalence
     (`evalMpolyC_realEnvN_eq_zero_iff`, `evalMpolyR3_one`, `evalMpolyR3_zero`)
   - `ZeroLocusRN`, `CommonZeroLocusRN`, `ZeroLocusR3`, `CommonZeroLocusR3`.
2. **Pure algebraic B-Rep theorems (`ℝ^n` and `ℝ³`):**
   - `IdealEquivQ` membership and common-zero transfer (`inIdealQ_of_idealSubsetQ`,
     `inIdealQ_iff_of_idealEquivQ`, `commonZeroLocusRN_iff_of_idealEquivQ`,
     `commonZeroLocusR3_iff_of_idealEquivQ`)
   - Disjointness via `1 ∈ ⟨G⟩` or Hilbert Nullstellensatz (`disjoint_RN_of_inIdealQ_one`,
     `disjoint_R3_of_inIdealQ_one`, `disjoint_RN_of_nullstellensatz_one`,
     `disjoint_R3_of_nullstellensatz_one`)
   - Exact surface inclusion & coincidence (`surface_inclusion_R3_of_nullstellensatz`,
     `surface_inclusion_R3_of_idealMem`, `surface_coincidence_R3_of_inclusions`,
     `surface_coincidence_R3_of_nullstellensatz`, `surface_coincidence_R3_of_idealMem`)
   - Buchberger disjointness and curve-surface incidence
     (`surface_pair_disjoint_R3_of_buchberger_one`, `curve_surface_incidence_R3_of_buchberger`).
3. **End-to-end closed-module WP soundness over `flintGroebnerModEnv` (`94` fns, `0` externs):**
   - `flintGroebner_ideal_mem_disjoint_R3_sound`
   - `flintGroebner_nullstellensatz_disjoint_R3_sound`
   - `flintGroebner_nullstellensatz_surface_inclusion_R3_sound`
   - `flintGroebner_divrem_ideal_q_R3_sound`
   - `flintGroebner_buchberger_incidence_R3_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Groebner
open LeanQbe.T.Examples.Flint.Spec

/-! ## 1. Real-Space Polynomial Evaluation (`ℝ^n` and `ℝ³`) -/

@[expose] public section

/-- Embed a real variable assignment `v : Nat → CReal` into `Nat → CComplex` with zero imaginary
part (`i ↦ (v i, 0)`). -/
def realEnvN (v : Nat → CReal) : Nat → CComplex :=
  fun i => (v i, 0)

/-- Embed a 3D Euclidean point `(x, y, z) ∈ ℝ³` into `Nat → CComplex` (`x₀=x, x₁=y, x₂=z`). -/
def realEnv3 (x y z : CReal) : Nat → CComplex :=
  realEnvN fun
    | 0 => x
    | 1 => y
    | 2 => z
    | _ => 0

/-- Evaluate an integer multivariate polynomial `p : FmpzMpoly` at `v : Nat → CReal` in `ℝ^n`. -/
def evalMpolyRN (p : FmpzMpoly) (v : Nat → CReal) : CReal :=
  (evalMpolyC p (realEnvN v)).1

/-- Evaluate a 3-variable integer polynomial `p : FmpzMpoly` at `(x, y, z) ∈ ℝ³`. -/
def evalMpolyR3 (p : FmpzMpoly) (x y z : CReal) : CReal :=
  evalMpolyRN p fun
    | 0 => x
    | 1 => y
    | 2 => z
    | _ => 0

/-- Real algebraic hypersurface `V_ℝ(F) ⊆ ℝ^n` defined by `F(v) = 0`. -/
def ZeroLocusRN (F : FmpzMpoly) : (Nat → CReal) → Prop :=
  fun v => evalMpolyRN F v = 0

/-- Common real zero locus `V_ℝ(Gs) ⊆ ℝ^n` where every `g ∈ Gs` vanishes. -/
def CommonZeroLocusRN (Gs : List FmpzMpoly) : (Nat → CReal) → Prop :=
  fun v => ∀ g ∈ Gs, evalMpolyRN g v = 0

/-- Implicit algebraic surface `V_ℝ(F) ⊆ ℝ³` defined by `F(x, y, z) = 0`. -/
def ZeroLocusR3 (F : FmpzMpoly) : CReal × CReal × CReal → Prop :=
  fun p => evalMpolyR3 F p.1 p.2.1 p.2.2 = 0

/-- Common real zero locus `V_ℝ(Gs) ⊆ ℝ³` of a system of implicit surfaces `Gs`. -/
def CommonZeroLocusR3 (Gs : List FmpzMpoly) : CReal × CReal × CReal → Prop :=
  fun p => ∀ g ∈ Gs, evalMpolyR3 g p.1 p.2.1 p.2.2 = 0

end

private theorem cAdd_imag_zero {z w : CComplex} (hz : z.2 = 0) (hw : w.2 = 0) :
    (CComplex.cAdd z w).2 = 0 := by
  dsimp [CComplex.cAdd]
  rw [hz, hw, CReal.add_zero]

private theorem cMul_imag_zero {z w : CComplex} (hz : z.2 = 0) (hw : w.2 = 0) :
    (CComplex.cMul z w).2 = 0 := by
  dsimp [CComplex.cMul]
  rw [hz, hw, CReal.mul_zero, CReal.zero_mul, CReal.add_zero]

private theorem caComplexPow_real_imag_zero (x : CReal) (e : Nat) :
    (caComplexPow (x, 0) e).2 = 0 := by
  induction e with
  | zero => rfl
  | succ k ih => exact cMul_imag_zero ih rfl

private theorem evalMonomialCAux_realEnvN_imag_zero (v : Nat → CReal) (idx : Nat) (es : MpolyExp) :
    (evalMonomialCAux (realEnvN v) idx es).2 = 0 := by
  induction es generalizing idx with
  | nil => rfl
  | cons e rest ih =>
    exact cMul_imag_zero (caComplexPow_real_imag_zero (v idx) e) (ih (idx + 1))

private theorem evalMpolyC_foldl_realEnvN_imag_zero (v : Nat → CReal) (ts : List MpolyTerm)
    (acc : CComplex) (hacc : acc.2 = 0) :
    (ts.foldl (fun a t =>
      CComplex.cAdd a (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
        (evalMonomialCAux (realEnvN v) 0 t.exp))) acc).2 = 0 := by
  induction ts generalizing acc with
  | nil => exact hacc
  | cons t rest ih =>
    exact ih _ (cAdd_imag_zero hacc
      (cMul_imag_zero rfl (evalMonomialCAux_realEnvN_imag_zero v 0 t.exp)))

public section

/-- Evaluating any `FmpzMpoly` on a real assignment `realEnvN v` has zero imaginary part. -/
theorem evalMpolyC_realEnvN_imag_zero (p : FmpzMpoly) (v : Nat → CReal) :
    (evalMpolyC p (realEnvN v)).2 = 0 :=
  evalMpolyC_foldl_realEnvN_imag_zero v p.terms (0, 0) rfl

/-- Complex vanishing on `realEnvN v` is equivalent to real vanishing `evalMpolyRN p v = 0`. -/
theorem evalMpolyC_realEnvN_eq_zero_iff (p : FmpzMpoly) (v : Nat → CReal) :
    evalMpolyC p (realEnvN v) = (0, 0) ↔ evalMpolyRN p v = 0 :=
  ⟨fun h => congrArg Prod.fst h,
   fun h => Prod.ext h (evalMpolyC_realEnvN_imag_zero p v)⟩

/-- Complex vanishing on `realEnv3 x y z` is equivalent to real vanishing in `ℝ³`. -/
theorem evalMpolyC_realEnv3_eq_zero_iff (p : FmpzMpoly) (x y z : CReal) :
    evalMpolyC p (realEnv3 x y z) = (0, 0) ↔ evalMpolyR3 p x y z = 0 :=
  evalMpolyC_realEnvN_eq_zero_iff p fun
    | 0 => x
    | 1 => y
    | 2 => z
    | _ => 0

/-- Constant polynomial `1` evaluates to `1` in `ℝ^n`. -/
theorem evalMpolyRN_one (nv : Nat) (v : Nat → CReal) :
    evalMpolyRN (mpolyOne nv) v = 1 := by
  unfold evalMpolyRN
  rw [gbEvalMpolyC_one]

/-- Zero polynomial `0` evaluates to `0` in `ℝ^n`. -/
theorem evalMpolyRN_zero (nv : Nat) (v : Nat → CReal) :
    evalMpolyRN (mpolyZero nv) v = 0 := rfl

/-- Constant polynomial `1` evaluates to `1` everywhere in `ℝ³`. -/
theorem evalMpolyR3_one (x y z : CReal) :
    evalMpolyR3 (mpolyOne 3) x y z = 1 :=
  evalMpolyRN_one 3 _

/-- Zero polynomial `0` evaluates to `0` everywhere in `ℝ³`. -/
theorem evalMpolyR3_zero (x y z : CReal) :
    evalMpolyR3 (mpolyZero 3) x y z = 0 := rfl

end

/-! ## 2. Pure Algebraic B-Rep Theorems (`ℝ^n` and `ℝ³`) -/

private theorem brepCanonLenOk {p : FmpzMpoly} (h : mpolyIsCanonical p) : mpolyExpLenOk p :=
  fun t ht => (h.1 t ht).2

private theorem gbScale_add_canon (c : Int) {a b : FmpzMpoly}
    (ha : mpolyIsCanonical a) (hb : mpolyIsCanonical b) (hnv : a.nvars = b.nvars) :
    gbScale c (mpolyAdd a b) = mpolyAdd (gbScale c a) (gbScale c b) := by
  have hab := mpolyAdd_isCanonical (brepCanonLenOk ha) (brepCanonLenOk hb) hnv
  have hsa := gbScale_isCanonical c a ha
  have hsb := gbScale_isCanonical c b hb
  apply mpolyIsCanonical_ext (gbScale_isCanonical c (mpolyAdd a b) hab)
    (mpolyAdd_isCanonical (brepCanonLenOk hsa) (brepCanonLenOk hsb) hnv) rfl
  intro e
  rw [gbScale_eq_mpolyScale, mpolyCoeffAt_scale, mpolyCoeffAt_add, mpolyCoeffAt_add,
    gbScale_eq_mpolyScale, gbScale_eq_mpolyScale, mpolyCoeffAt_scale, mpolyCoeffAt_scale,
    Int.mul_add]

private theorem inIdealQ_zero_canon (B : List FmpzMpoly) (nv : Nat)
    (hB : ∀ b ∈ B, b.nvars = nv ∧ mpolyIsCanonical b) :
    InIdealQ B (mpolyZero nv) := by
  refine ⟨1, List.replicate B.length (mpolyZero nv), by decide, by simp, ?_, ?_⟩
  · intro q hq
    rw [List.eq_of_mem_replicate hq]
    exact ⟨rfl, mpolyZero_isCanonical nv⟩
  · exact (gbLinearComb_replicate_zero_eq nv B hB).symm

private theorem gbLinearComb_mul_left_canon (nv : Nat) (c : FmpzMpoly) (qs gs : List FmpzMpoly)
    (hc : c.nvars = nv ∧ mpolyIsCanonical c)
    (hqs : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hgs : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    mpolyMul c (gbLinearComb nv qs gs) = gbLinearComb nv (qs.map (mpolyMul c)) gs := by
  induction qs generalizing gs with
  | nil =>
    cases gs <;> simp only [List.map_nil, gbLinearComb_nil]
    · rw [← hc.1]; exact mpolyMul_zero (brepCanonLenOk hc.2)
    · simp only [gbLinearComb, List.zip_nil_left, List.foldl_nil]
      rw [← hc.1]; exact mpolyMul_zero (brepCanonLenOk hc.2)
  | cons q qt ih =>
    cases gs with
    | nil =>
      simp only [gbLinearComb, List.zip_nil_right, List.foldl_nil]
      rw [← hc.1]; exact mpolyMul_zero (brepCanonLenOk hc.2)
    | cons g gt =>
      have hq0 := hqs q (List.Mem.head _)
      have hg0 := hgs g (List.Mem.head _)
      have hqt := fun x hx => hqs x (List.Mem.tail _ hx)
      have hgt := fun x hx => hgs x (List.Mem.tail _ hx)
      have hcqCan := mpolyMul_isCanonical (brepCanonLenOk hc.2) (brepCanonLenOk hq0.2)
        (hc.1.trans hq0.1.symm)
      have hqgCan := mpolyMul_isCanonical (brepCanonLenOk hq0.2) (brepCanonLenOk hg0.2)
        (hq0.1.trans hg0.1.symm)
      have hgc := gbLinearComb_isCanonical nv qt gt hqt hgt
      have hmap : ∀ x ∈ qt.map (mpolyMul c), x.nvars = nv ∧ mpolyIsCanonical x := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨q', hq', rfl⟩
        have h' := hqt q' hq'
        exact ⟨hc.1, mpolyMul_isCanonical (brepCanonLenOk hc.2) (brepCanonLenOk h'.2)
          (hc.1.trans h'.1.symm)⟩
      rw [gbLinearComb_cons nv q g qt gt hq0 hg0 hqt hgt, List.map_cons,
        gbLinearComb_cons nv (mpolyMul c q) g _ gt ⟨hc.1, hcqCan⟩ hg0 hmap hgt,
        mpolyMul_add (brepCanonLenOk hc.2) (brepCanonLenOk hqgCan) (brepCanonLenOk hgc.2)
          (hc.1.trans hq0.1.symm) (hq0.1.trans hgc.1.symm),
        ← mpolyMul_assoc (brepCanonLenOk hc.2) (brepCanonLenOk hq0.2) (brepCanonLenOk hg0.2)
          (hc.1.trans hq0.1.symm) (hq0.1.trans hg0.1.symm),
        ih gt hqt hgt]

private theorem inIdealQ_mul_left_canon (B : List FmpzMpoly) (c f : FmpzMpoly)
    (hc : c.nvars = f.nvars ∧ mpolyIsCanonical c) (hf : mpolyIsCanonical f)
    (hB : ∀ b ∈ B, b.nvars = f.nvars ∧ mpolyIsCanonical b) (hMem : InIdealQ B f) :
    InIdealQ B (mpolyMul c f) := by
  obtain ⟨d, qs, hd, hlen, hqs, heq⟩ := hMem
  have hcfNv : (mpolyMul c f).nvars = f.nvars := hc.1
  refine ⟨d, qs.map (mpolyMul c), hd, by simp [hlen], ?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    have h0 := hqs q0 hq0
    exact ⟨rfl, mpolyMul_isCanonical (brepCanonLenOk hc.2) (brepCanonLenOk h0.2)
      (hc.1.trans h0.1.symm)⟩
  · rw [hcfNv, ← gbLinearComb_mul_left_canon f.nvars c qs B hc hqs hB, ← heq]
    have hsc := gbScale_isCanonical d f hf
    rw [mpolyMul_comm (brepCanonLenOk hc.2) (brepCanonLenOk hsc) hc.1,
      mul_gbScale_left_pub d hf hc.2 hc.1.symm,
      mpolyMul_comm (brepCanonLenOk hf) (brepCanonLenOk hc.2) hc.1.symm]

private theorem inIdealQ_add_canon (B : List FmpzMpoly) (f1 f2 : FmpzMpoly)
    (hf1 : mpolyIsCanonical f1) (hf2 : mpolyIsCanonical f2) (hnv : f1.nvars = f2.nvars)
    (hB : ∀ b ∈ B, b.nvars = f1.nvars ∧ mpolyIsCanonical b)
    (h1 : InIdealQ B f1) (h2 : InIdealQ B f2) :
    InIdealQ B (mpolyAdd f1 f2) := by
  obtain ⟨d1, q1, hd1, hlen1, hq1, heq1⟩ := h1
  obtain ⟨d2, q2, hd2, hlen2, hq2, heq2⟩ := h2
  have hq2' : ∀ q ∈ q2, q.nvars = f1.nvars ∧ mpolyIsCanonical q := fun q hq => by
    rw [hnv]; exact hq2 q hq
  have hq1s : ∀ q ∈ q1.map (gbScale d2), q.nvars = f1.nvars ∧ mpolyIsCanonical q := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    have h0 := hq1 q0 hq0
    exact ⟨h0.1, gbScale_isCanonical d2 q0 h0.2⟩
  have hq2s : ∀ q ∈ q2.map (gbScale d1), q.nvars = f1.nvars ∧ mpolyIsCanonical q := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    have h0 := hq2' q0 hq0
    exact ⟨h0.1, gbScale_isCanonical d1 q0 h0.2⟩
  refine ⟨d2 * d1, List.zipWith mpolyAdd (q1.map (gbScale d2)) (q2.map (gbScale d1)),
    Int.mul_pos hd2 hd1, by simp [hlen1, hlen2], ?_, ?_⟩
  · intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨k, hk, rfl⟩
    rw [List.length_zipWith, List.length_map, List.length_map, hlen1, hlen2, Nat.min_self] at hk
    rw [List.getElem_zipWith]
    have hx := hq1s ((q1.map (gbScale d2))[k]'(by simp [hlen1, hk])) (List.getElem_mem _)
    have hy := hq2s ((q2.map (gbScale d1))[k]'(by simp [hlen2, hk])) (List.getElem_mem _)
    exact ⟨hx.1, mpolyAdd_isCanonical (brepCanonLenOk hx.2) (brepCanonLenOk hy.2)
      (hx.1.trans hy.1.symm)⟩
  · rw [show (mpolyAdd f1 f2).nvars = f1.nvars from rfl,
      gbLinearComb_zipWith_add_eq f1.nvars _ _ B (by simp [hlen1]) (by simp [hlen2]) hq1s hq2s hB,
      ← gbLinearComb_map_scale d2 hq1 hB, ← gbLinearComb_map_scale d1 hq2' hB,
      ← heq1, hnv, ← heq2,
      gbScale_mul_assoc_pub d2 d1 hf1, gbScale_mul_assoc_pub d1 d2 hf2, Int.mul_comm d1 d2,
      gbScale_add_canon (d2 * d1) hf1 hf2 hnv]

private theorem inIdealQ_gbLinearComb_canon (B : List FmpzMpoly) (nv : Nat)
    (qs fs : List FmpzMpoly) (hlen : qs.length = fs.length)
    (hqs : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hfs : ∀ f ∈ fs, f.nvars = nv ∧ mpolyIsCanonical f)
    (hB : ∀ b ∈ B, b.nvars = nv ∧ mpolyIsCanonical b)
    (hSub : IdealSubsetQ fs B) :
    InIdealQ B (gbLinearComb nv qs fs) := by
  induction qs generalizing fs with
  | nil =>
    cases fs with
    | nil => exact inIdealQ_zero_canon B nv hB
    | cons _ _ => simp at hlen
  | cons q qt ih =>
    cases fs with
    | nil => simp at hlen
    | cons f ft =>
      have hq0 := hqs q (List.Mem.head _)
      have hf0 := hfs f (List.Mem.head _)
      have hqt := fun x hx => hqs x (List.Mem.tail _ hx)
      have hft := fun x hx => hfs x (List.Mem.tail _ hx)
      rw [gbLinearComb_cons nv q f qt ft hq0 hf0 hqt hft]
      have hqf : InIdealQ B (mpolyMul q f) :=
        inIdealQ_mul_left_canon B q f ⟨hq0.1.trans hf0.1.symm, hq0.2⟩ hf0.2
          (fun b hb => by rw [hf0.1]; exact hB b hb) (hSub f (List.Mem.head _))
      have hrest : InIdealQ B (gbLinearComb nv qt ft) :=
        ih ft (Nat.succ.inj hlen) hqt hft (fun x hx => hSub x (List.Mem.tail _ hx))
      have hgc := gbLinearComb_isCanonical nv qt ft hqt hft
      exact inIdealQ_add_canon B (mpolyMul q f) (gbLinearComb nv qt ft)
        (mpolyMul_isCanonical (brepCanonLenOk hq0.2) (brepCanonLenOk hf0.2)
          (hq0.1.trans hf0.1.symm))
        hgc.2 (hq0.1.trans hgc.1.symm)
        (fun b hb => by rw [show (mpolyMul q f).nvars = nv from hq0.1]; exact hB b hb)
        hqf hrest

public section

/-- Ideal membership transfers along ideal inclusion `IdealSubsetQ A B`. -/
theorem inIdealQ_of_idealSubsetQ (A B : List FmpzMpoly) (nv : Nat) (f : FmpzMpoly)
    (hA : ∀ a ∈ A, a.nvars = nv ∧ mpolyIsCanonical a)
    (hB : ∀ b ∈ B, b.nvars = nv ∧ mpolyIsCanonical b)
    (hfNv : f.nvars = nv) (hfC : mpolyIsCanonical f)
    (hSub : IdealSubsetQ A B) (hMem : InIdealQ A f) :
    InIdealQ B f := by
  obtain ⟨d, qs, hd, hlen, hqs0, heq⟩ := hMem
  have hqs : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q := fun q hq =>
    let h := hqs0 q hq; ⟨h.1.trans hfNv, h.2⟩
  have hlcMem : InIdealQ B (gbLinearComb nv qs A) :=
    inIdealQ_gbLinearComb_canon B nv qs A hlen hqs hA hB hSub
  rw [hfNv] at heq
  rw [← heq] at hlcMem
  obtain ⟨d2, q2, hd2, hlen2, hq2, heq2⟩ := hlcMem
  refine ⟨d2 * d, q2, Int.mul_pos hd2 hd, hlen2, hq2, ?_⟩
  rw [← gbScale_mul_assoc_pub d2 d hfC]
  exact heq2

/-- Equivalent ideals (`IdealEquivQ A B`) have identical membership for canonical `nv`-var
polynomials. -/
theorem inIdealQ_iff_of_idealEquivQ (A B : List FmpzMpoly) (nv : Nat) (f : FmpzMpoly)
    (hA : ∀ a ∈ A, a.nvars = nv ∧ mpolyIsCanonical a)
    (hB : ∀ b ∈ B, b.nvars = nv ∧ mpolyIsCanonical b)
    (hfNv : f.nvars = nv) (hfC : mpolyIsCanonical f)
    (hEq : IdealEquivQ A B) :
    InIdealQ A f ↔ InIdealQ B f :=
  ⟨inIdealQ_of_idealSubsetQ A B nv f hA hB hfNv hfC hEq.1,
   inIdealQ_of_idealSubsetQ B A nv f hB hA hfNv hfC hEq.2⟩

/-- Equivalent ideals (`IdealEquivQ Gs Hs`) cut out the exact same real zero locus in `ℝ^n`. -/
theorem commonZeroLocusRN_iff_of_idealEquivQ (Gs Hs : List FmpzMpoly) (nv : Nat)
    (hGs : ∀ g ∈ Gs, g.nvars = nv ∧ mpolyIsCanonical g)
    (hHs : ∀ h ∈ Hs, h.nvars = nv ∧ mpolyIsCanonical h)
    (hEq : IdealEquivQ Gs Hs) :
    ∀ v : Nat → CReal, CommonZeroLocusRN Gs v ↔ CommonZeroLocusRN Hs v := by
  intro v
  constructor
  · intro hv h hh
    have hh0 := hHs h hh
    have hz := evalMpolyC_eq_zero_of_inIdealQ Gs h (realEnvN v)
      (fun g hg =>
        ⟨(hGs g hg).1.trans hh0.1.symm, (hGs g hg).2,
         (evalMpolyC_realEnvN_eq_zero_iff g v).mpr (hv g hg)⟩)
      (hEq.2 h hh)
    exact (evalMpolyC_realEnvN_eq_zero_iff h v).mp hz
  · intro hv g hg
    have hg0 := hGs g hg
    have hz := evalMpolyC_eq_zero_of_inIdealQ Hs g (realEnvN v)
      (fun h hh =>
        ⟨(hHs h hh).1.trans hg0.1.symm, (hHs h hh).2,
         (evalMpolyC_realEnvN_eq_zero_iff h v).mpr (hv h hh)⟩)
      (hEq.1 g hg)
    exact (evalMpolyC_realEnvN_eq_zero_iff g v).mp hz

/-- Equivalent ideals (`IdealEquivQ Gs Hs`) cut out the exact same real zero locus in `ℝ³`. -/
theorem commonZeroLocusR3_iff_of_idealEquivQ (Gs Hs : List FmpzMpoly)
    (hGs : ∀ g ∈ Gs, g.nvars = 3 ∧ mpolyIsCanonical g)
    (hHs : ∀ h ∈ Hs, h.nvars = 3 ∧ mpolyIsCanonical h)
    (hEq : IdealEquivQ Gs Hs) :
    ∀ p : CReal × CReal × CReal, CommonZeroLocusR3 Gs p ↔ CommonZeroLocusR3 Hs p :=
  fun p => commonZeroLocusRN_iff_of_idealEquivQ Gs Hs 3 hGs hHs hEq
    (fun | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2 | _ => 0)

/-- **Disjointness in `ℝ^n` from `1 ∈ ⟨Gs⟩`:** if `mpolyOne nv ∈ ⟨Gs⟩`, then the real zero locus
`V_ℝ(Gs) ⊆ ℝ^n` is empty. -/
theorem disjoint_RN_of_inIdealQ_one (Gs : List FmpzMpoly) (nv : Nat)
    (hGs : ∀ g ∈ Gs, g.nvars = nv ∧ mpolyIsCanonical g)
    (hOne : InIdealQ Gs (mpolyOne nv)) :
    ¬ ∃ v : Nat → CReal, CommonZeroLocusRN Gs v := by
  rintro ⟨v, hv⟩
  have hz := evalMpolyC_eq_zero_of_inIdealQ Gs (mpolyOne nv) (realEnvN v)
    (fun g hg =>
      ⟨(hGs g hg).1, (hGs g hg).2,
       (evalMpolyC_realEnvN_eq_zero_iff g v).mpr (hv g hg)⟩)
    hOne
  rw [gbEvalMpolyC_one] at hz
  exact CReal.one_ne_zero (congrArg Prod.fst hz)

/-- **Surface-System Disjointness in `ℝ³` from `1 ∈ ⟨Gs⟩`:** if `mpolyOne 3 ∈ ⟨Gs⟩`, then no
real point `(x, y, z) ∈ ℝ³` lies on all surfaces in `Gs`. -/
theorem disjoint_R3_of_inIdealQ_one (Gs : List FmpzMpoly)
    (hGs : ∀ g ∈ Gs, g.nvars = 3 ∧ mpolyIsCanonical g)
    (hOne : InIdealQ Gs (mpolyOne 3)) :
    ¬ ∃ p : CReal × CReal × CReal, CommonZeroLocusR3 Gs p := by
  rintro ⟨⟨x, y, z⟩, hp⟩
  exact disjoint_RN_of_inIdealQ_one Gs 3 hGs hOne
    ⟨fun | 0 => x | 1 => y | 2 => z | _ => 0, hp⟩

/-- **Disjointness in `ℝ^n` from Nullstellensatz Certificate for `1`:** a valid
`NullstellensatzCert` witnessing `1 ∈ √⟨Gs⟩` certifies `V_ℝ(Gs) = ∅` in `ℝ^n`. -/
theorem disjoint_RN_of_nullstellensatz_one (Gs : List FmpzMpoly) (nv : Nat)
    (c : NullstellensatzCert)
    (hGs : ∀ g ∈ Gs, g.nvars = nv ∧ mpolyIsCanonical g)
    (hCert : NullstellensatzCert.Valid Gs (mpolyOne nv) c) :
    ¬ ∃ v : Nat → CReal, CommonZeroLocusRN Gs v := by
  rintro ⟨v, hv⟩
  have hz := nullstellensatzCert_sound Gs (mpolyOne nv) c (mpolyOne_isCanonical nv) hCert
    (realEnvN v)
    (fun g hg =>
      ⟨(hGs g hg).1, (hGs g hg).2,
       (evalMpolyC_realEnvN_eq_zero_iff g v).mpr (hv g hg)⟩)
  rw [gbEvalMpolyC_one] at hz
  exact CReal.one_ne_zero (congrArg Prod.fst hz)

/-- **Surface-System Disjointness in `ℝ³` from Nullstellensatz Certificate for `1`:** a valid
`NullstellensatzCert` witnessing `1 ∈ √⟨Gs⟩` certifies `V_ℝ(Gs) = ∅` in `ℝ³`. -/
theorem disjoint_R3_of_nullstellensatz_one (Gs : List FmpzMpoly) (c : NullstellensatzCert)
    (hGs : ∀ g ∈ Gs, g.nvars = 3 ∧ mpolyIsCanonical g)
    (hCert : NullstellensatzCert.Valid Gs (mpolyOne 3) c) :
    ¬ ∃ p : CReal × CReal × CReal, CommonZeroLocusR3 Gs p := by
  rintro ⟨⟨x, y, z⟩, hp⟩
  exact disjoint_RN_of_nullstellensatz_one Gs 3 c hGs hCert
    ⟨fun | 0 => x | 1 => y | 2 => z | _ => 0, hp⟩

/-- **Surface Inclusion in `ℝ³` from Nullstellensatz:** `NullstellensatzCert.Valid [F2] F1 c`
certifies `V_ℝ(F2) ⊆ V_ℝ(F1)`. -/
theorem surface_inclusion_R3_of_nullstellensatz (F1 F2 : FmpzMpoly) (c : NullstellensatzCert)
    (hF1 : F1.nvars = 3 ∧ mpolyIsCanonical F1)
    (hF2 : F2.nvars = 3 ∧ mpolyIsCanonical F2)
    (hCert : NullstellensatzCert.Valid [F2] F1 c) :
    ∀ p : CReal × CReal × CReal, ZeroLocusR3 F2 p → ZeroLocusR3 F1 p := by
  intro p hp
  have hz := nullstellensatzCert_sound [F2] F1 c hF1.2 hCert (realEnv3 p.1 p.2.1 p.2.2)
    (fun g hg => by
      have hEq : g = F2 := List.mem_singleton.mp hg
      rw [hEq]
      exact ⟨hF2.1.trans hF1.1.symm, hF2.2,
        (evalMpolyC_realEnv3_eq_zero_iff F2 p.1 p.2.1 p.2.2).mpr hp⟩)
  exact (evalMpolyC_realEnv3_eq_zero_iff F1 p.1 p.2.1 p.2.2).mp hz

/-- **Surface Inclusion in `ℝ³` from Ideal Membership:** `IdealMemCert.Valid [F2] F1 c`
certifies `V_ℝ(F2) ⊆ V_ℝ(F1)`. -/
theorem surface_inclusion_R3_of_idealMem (F1 F2 : FmpzMpoly) (c : IdealMemCert)
    (hF1Nv : F1.nvars = 3)
    (hF2 : F2.nvars = 3 ∧ mpolyIsCanonical F2)
    (hCert : IdealMemCert.Valid [F2] F1 c) :
    ∀ p : CReal × CReal × CReal, ZeroLocusR3 F2 p → ZeroLocusR3 F1 p := by
  intro p hp
  have hz := (idealMemCert_sound [F2] F1 c hCert).2 (realEnv3 p.1 p.2.1 p.2.2)
    (fun g hg => by
      have hEq : g = F2 := List.mem_singleton.mp hg
      rw [hEq]
      exact ⟨hF2.1.trans hF1Nv.symm, hF2.2,
        (evalMpolyC_realEnv3_eq_zero_iff F2 p.1 p.2.1 p.2.2).mpr hp⟩)
  exact (evalMpolyC_realEnv3_eq_zero_iff F1 p.1 p.2.1 p.2.2).mp hz

/-- **Two-Step Surface-Coincidence Composition (`ℝ³`):** mutual zero-locus inclusion
`V_ℝ(F1) ⊆ V_ℝ(F2)` and `V_ℝ(F2) ⊆ V_ℝ(F1)` yields exact surface coincidence
`ZeroLocusR3 F1 p ↔ ZeroLocusR3 F2 p`. -/
theorem surface_coincidence_R3_of_inclusions (F1 F2 : FmpzMpoly)
    (h12 : ∀ p : CReal × CReal × CReal, ZeroLocusR3 F1 p → ZeroLocusR3 F2 p)
    (h21 : ∀ p : CReal × CReal × CReal, ZeroLocusR3 F2 p → ZeroLocusR3 F1 p) :
    ∀ p : CReal × CReal × CReal, ZeroLocusR3 F1 p ↔ ZeroLocusR3 F2 p :=
  fun p => ⟨h12 p, h21 p⟩

/-- **Exact Surface Coincidence in `ℝ³` via Nullstellensatz:** mutual radical membership
`F1 ∈ √⟨F2⟩` and `F2 ∈ √⟨F1⟩` certifies exact coincidence `V_ℝ(F1) = V_ℝ(F2)`. -/
theorem surface_coincidence_R3_of_nullstellensatz (F1 F2 : FmpzMpoly)
    (c1 c2 : NullstellensatzCert)
    (hF1 : F1.nvars = 3 ∧ mpolyIsCanonical F1)
    (hF2 : F2.nvars = 3 ∧ mpolyIsCanonical F2)
    (hc1 : NullstellensatzCert.Valid [F2] F1 c1)
    (hc2 : NullstellensatzCert.Valid [F1] F2 c2) :
    ∀ p : CReal × CReal × CReal, ZeroLocusR3 F1 p ↔ ZeroLocusR3 F2 p :=
  surface_coincidence_R3_of_inclusions F1 F2
    (surface_inclusion_R3_of_nullstellensatz F2 F1 c2 hF2 hF1 hc2)
    (surface_inclusion_R3_of_nullstellensatz F1 F2 c1 hF1 hF2 hc1)

/-- **Exact Surface Coincidence in `ℝ³` via Ideal Membership:** mutual ideal membership
`F1 ∈ ⟨F2⟩` and `F2 ∈ ⟨F1⟩` certifies exact coincidence `V_ℝ(F1) = V_ℝ(F2)`. -/
theorem surface_coincidence_R3_of_idealMem (F1 F2 : FmpzMpoly)
    (c1 c2 : IdealMemCert)
    (hF1 : F1.nvars = 3 ∧ mpolyIsCanonical F1)
    (hF2 : F2.nvars = 3 ∧ mpolyIsCanonical F2)
    (hc1 : IdealMemCert.Valid [F2] F1 c1)
    (hc2 : IdealMemCert.Valid [F1] F2 c2) :
    ∀ p : CReal × CReal × CReal, ZeroLocusR3 F1 p ↔ ZeroLocusR3 F2 p :=
  surface_coincidence_R3_of_inclusions F1 F2
    (surface_inclusion_R3_of_idealMem F2 F1 c2 hF2.1 hF1 hc2)
    (surface_inclusion_R3_of_idealMem F1 F2 c1 hF1.1 hF2 hc1)

/-- **Buchberger Surface-Pair Disjointness (`ℝ³`):** if `OutGs` is a Gröbner basis equivalent to
`Gs` (`IdealEquivQ Gs OutGs ∧ IsGroebnerBasis OutGs 3`) and `mpolyOne 3` reduces to `0` modulo
`OutGs`, then `V_ℝ(Gs) = ∅` in `ℝ³`. -/
theorem surface_pair_disjoint_R3_of_buchberger_one (Gs OutGs : List FmpzMpoly)
    (d : Int) (qs : List FmpzMpoly)
    (hGs : ∀ g ∈ Gs, g.nvars = 3 ∧ mpolyIsCanonical g)
    (hEq : IdealEquivQ Gs OutGs)
    (hGB : IsGroebnerBasis OutGs 3)
    (hDiv : mpolyDivremIdealQSpec d qs (mpolyZero 3) (mpolyOne 3) OutGs) :
    ¬ ∃ p : CReal × CReal × CReal, CommonZeroLocusR3 Gs p := by
  have hOneOut : InIdealQ OutGs (mpolyOne 3) :=
    inIdealQ_of_divremIdealQ_zero d qs (mpolyOne 3) OutGs hGB.1 hDiv
  have hOneIn : InIdealQ Gs (mpolyOne 3) :=
    inIdealQ_of_idealSubsetQ OutGs Gs 3 (mpolyOne 3) hGB.1 hGs rfl
      (mpolyOne_isCanonical 3) hEq.2 hOneOut
  exact disjoint_R3_of_inIdealQ_one Gs hGs hOneIn

/-- **Buchberger Curve-Surface Incidence (`ℝ³`):** if `OutGs` is a Gröbner basis for `InGs` and
`Rem` is a reduced pseudo-division remainder of `F` modulo `OutGs`, then `F ∈ ⟨InGs⟩ ↔ Rem = 0`
and `Rem = 0` certifies that every point on the intersection curve `V_ℝ(InGs)` lies on `V_ℝ(F)`. -/
theorem curve_surface_incidence_R3_of_buchberger (InGs OutGs : List FmpzMpoly)
    (d : Int) (qs : List FmpzMpoly) (Rem F : FmpzMpoly)
    (hInGs : ∀ g ∈ InGs, g.nvars = 3 ∧ mpolyIsCanonical g)
    (hF : F.nvars = 3 ∧ mpolyIsCanonical F)
    (hEq : IdealEquivQ InGs OutGs)
    (hGB : IsGroebnerBasis OutGs 3)
    (hDiv : mpolyDivremIdealQSpec d qs Rem F OutGs) :
    (InIdealQ InGs F ↔ Rem = mpolyZero 3) ∧
    (Rem = mpolyZero 3 → ∀ p : CReal × CReal × CReal,
      CommonZeroLocusR3 InGs p → ZeroLocusR3 F p) := by
  have hIff : InIdealQ InGs F ↔ Rem = mpolyZero 3 :=
    (inIdealQ_iff_of_idealEquivQ InGs OutGs 3 F hInGs hGB.1 hF.1 hF.2 hEq).trans
      (groebner_ideal_mem_iff_rem_zero OutGs 3 d qs Rem F hGB hF.1 hF.2 hDiv)
  refine ⟨hIff, fun hRem p hp => ?_⟩
  have hMem : InIdealQ InGs F := hIff.mpr hRem
  have hz := evalMpolyC_eq_zero_of_inIdealQ InGs F (realEnv3 p.1 p.2.1 p.2.2)
    (fun g hg =>
      ⟨(hInGs g hg).1.trans hF.1.symm, (hInGs g hg).2,
       (evalMpolyC_realEnv3_eq_zero_iff g p.1 p.2.1 p.2.2).mpr (hp g hg)⟩)
    hMem
  exact (evalMpolyC_realEnv3_eq_zero_iff F p.1 p.2.1 p.2.2).mp hz

end

/-! ## 3. Closed-Module WP Soundness over `flintGroebnerModEnv` (`94` fns, `0` externs) -/

private theorem fmpzMpolyArrayAt_canon_loc {st : PoolState} {p : BitVec 64} {Gs : List FmpzMpoly}
    {m : Mem 64} (h : FmpzMpolyArrayAt st p Gs m) : ∀ g ∈ Gs, mpolyIsCanonical g := by
  induction Gs generalizing p m with
  | nil => intro _ hg; cases hg
  | cons g gs ih =>
    obtain ⟨m1, m2, _, _, h1, h2⟩ := sep_iff.mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxs
    · obtain ⟨_, _, _, _, _, hCan, _⟩ := h1; exact hCan
    · exact ih h2 x hxs

private theorem fmpzMpolyAt_canon_loc {st : PoolState} {p : BitVec 64} {F : FmpzMpoly}
    {m : Mem 64} (h : FmpzMpolyAt st p F m) : mpolyIsCanonical F := by
  obtain ⟨_, _, _, _, _, hCan, _⟩ := h
  exact hCan

public section

/-- **Closed-Module WP Soundness (`gb_check_ideal_mem` → `ℝ³` Surface Disjointness):**
running `gb_check_ideal_mem` in `flintGroebnerModEnv` (`94` fns, `0` externs, `<= std3`) on
`F = mpolyOne 3` and `3`-var surface system `Gs` (`rc = 1#64`) unconditionally certifies
`¬ ∃ p : CReal × CReal × CReal, CommonZeroLocusR3 Gs p`. -/
theorem flintGroebner_ideal_mem_disjoint_R3_sound
    {ctxPtr fPtr gensPtr qsPtr ngens scaleH : BitVec 64} {st : PoolState} {ar : ArenaState}
    {Gs Qs : List FmpzMpoly} {d : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf)
    (hGsLen : Gs.length = ngens.toNat) (hQsLen : Qs.length = ngens.toNat)
    (hGsNv : ∀ g ∈ Gs, g.nvars = 3) (hQsNv : ∀ q ∈ Qs, q.nvars = 3)
    (hSc : BigInt.Denotes st scaleH d)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyAt st fPtr (mpolyOne 3) ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ FmpzMpolyArrayAt st qsPtr Qs ⋆ R) m) :
    Func.wp flintGroebnerModEnv gb_check_ideal_mem.body
      (ctxPtr, fPtr, gensPtr, qsPtr, ngens, scaleH, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState),
        (r.1 = 0#64 ∨ r.1 = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar' ∧
        (r.1 = 1#64 → InIdealQ Gs (mpolyOne 3) ∧
          ¬ ∃ p : CReal × CReal × CReal, CommonZeroLocusR3 Gs p) ∧
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyAt st' fPtr (mpolyOne 3) ⋆
         FmpzMpolyArrayAt st' gensPtr Gs ⋆ FmpzMpolyArrayAt st' qsPtr Qs ⋆ R) m')
      (fun _ _ _ _ => False) := by
  refine wp_mono ?_ (fun _ _ _ _ h => h) _ m
    (flintGroebner_ideal_mem_sound hst har (by decide) hGsLen hQsLen hGsNv hQsNv hSc hm)
  rintro r m' ⟨st', ar', hrc, hst', hExtSt, har', hExtAr, hPost, hm'⟩
  refine ⟨st', ar', hrc, hst', hExtSt, har', hExtAr, fun h1 => ?_, hm'⟩
  obtain ⟨hIn, hComplex⟩ := hPost h1
  refine ⟨hIn, ?_⟩
  rintro ⟨⟨x, y, z⟩, hp⟩
  have hz := hComplex (realEnv3 x y z)
    (fun g hg => (evalMpolyC_realEnv3_eq_zero_iff g x y z).mpr (hp g hg))
  rw [gbEvalMpolyC_one] at hz
  exact CReal.one_ne_zero (congrArg Prod.fst hz)

/-- **Closed-Module WP Soundness (`gb_check_nullstellensatz` → `ℝ³` Surface Disjointness):**
running `gb_check_nullstellensatz` in `flintGroebnerModEnv` (`94` fns, `0` externs, `<= std3`) on
`F = mpolyOne 3` and `3`-var surface system `Gs` (`rc = 1#64`) unconditionally certifies
`¬ ∃ p : CReal × CReal × CReal, CommonZeroLocusR3 Gs p`. -/
theorem flintGroebner_nullstellensatz_disjoint_R3_sound
    {ctxPtr fPtr gensPtr qsPtr ngens scaleH : BitVec 64} {st : PoolState} {ar : ArenaState}
    {qRab : FmpzMpoly} {Gs Qs : List FmpzMpoly} {d : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf)
    (hGsLen : Gs.length = ngens.toNat) (hQsLen : Qs.length = ngens.toNat)
    (hng56 : ngens.toNat + 1 < 2 ^ 56) (hGsNv : ∀ g ∈ Gs, g.nvars = 3)
    (hqRabNv : qRab.nvars = 4) (hQsNv : ∀ q ∈ Qs, q.nvars = 4)
    (hSc : BigInt.Denotes st scaleH d)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyAt st fPtr (mpolyOne 3) ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ FmpzMpolyArrayAt st qsPtr (qRab :: Qs) ⋆ R) m) :
    Func.wp flintGroebnerModEnv gb_check_nullstellensatz.body
      (ctxPtr, fPtr, gensPtr, qsPtr, ngens, scaleH, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState),
        (r.1 = 0#64 ∨ r.1 = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar' ∧
        (r.1 = 1#64 → NullstellensatzCert.Valid Gs (mpolyOne 3) ⟨d, qRab, Qs⟩ ∧
          ¬ ∃ p : CReal × CReal × CReal, CommonZeroLocusR3 Gs p) ∧
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyAt st' fPtr (mpolyOne 3) ⋆
         FmpzMpolyArrayAt st' gensPtr Gs ⋆ FmpzMpolyArrayAt st' qsPtr (qRab :: Qs) ⋆ R) m')
      (fun _ _ _ _ => False) := by
  refine wp_mono ?_ (fun _ _ _ _ h => h) _ m
    (flintGroebner_nullstellensatz_sound hst har (by decide) hGsLen hQsLen hng56 hGsNv
      hqRabNv hQsNv hSc hm)
  rintro r m' ⟨st', ar', hrc, hst', hExtSt, har', hExtAr, hPost, hm'⟩
  refine ⟨st', ar', hrc, hst', hExtSt, har', hExtAr, fun h1 => ?_, hm'⟩
  obtain ⟨hValid, hComplex⟩ := hPost h1
  refine ⟨hValid, ?_⟩
  rintro ⟨⟨x, y, z⟩, hp⟩
  have hz := hComplex (realEnv3 x y z)
    (fun g hg => (evalMpolyC_realEnv3_eq_zero_iff g x y z).mpr (hp g hg))
  rw [gbEvalMpolyC_one] at hz
  exact CReal.one_ne_zero (congrArg Prod.fst hz)

/-- **Closed-Module WP Soundness (`gb_check_nullstellensatz` → `ℝ³` Surface Inclusion):**
running `gb_check_nullstellensatz` in `flintGroebnerModEnv` (`94` fns, `0` externs, `<= std3`) on
`(F1, [F2])` (`rc = 1#64`) certifies
`∀ p : CReal × CReal × CReal, ZeroLocusR3 F2 p → ZeroLocusR3 F1 p`.
Two calls composed via `surface_coincidence_R3_of_inclusions` certify exact surface coincidence
`ZeroLocusR3 F1 p ↔ ZeroLocusR3 F2 p`. -/
theorem flintGroebner_nullstellensatz_surface_inclusion_R3_sound
    {ctxPtr fPtr gensPtr qsPtr scaleH : BitVec 64} {st : PoolState} {ar : ArenaState}
    {F1 F2 qRab q2 : FmpzMpoly} {d : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf)
    (hF1Nv : F1.nvars = 3) (hF2Nv : F2.nvars = 3)
    (hqRabNv : qRab.nvars = 4) (hq2Nv : q2.nvars = 4)
    (hSc : BigInt.Denotes st scaleH d)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyAt st fPtr F1 ⋆
      FmpzMpolyArrayAt st gensPtr [F2] ⋆ FmpzMpolyArrayAt st qsPtr [qRab, q2] ⋆ R) m) :
    Func.wp flintGroebnerModEnv gb_check_nullstellensatz.body
      (ctxPtr, fPtr, gensPtr, qsPtr, 1#64, scaleH, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState),
        (r.1 = 0#64 ∨ r.1 = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar' ∧
        (r.1 = 1#64 → NullstellensatzCert.Valid [F2] F1 ⟨d, qRab, [q2]⟩ ∧
          ∀ p : CReal × CReal × CReal, ZeroLocusR3 F2 p → ZeroLocusR3 F1 p) ∧
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyAt st' fPtr F1 ⋆
         FmpzMpolyArrayAt st' gensPtr [F2] ⋆ FmpzMpolyArrayAt st' qsPtr [qRab, q2] ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hnv56 : F1.nvars + 1 < 2 ^ 56 := by rw [hF1Nv]; decide
  have hGsNv : ∀ g ∈ [F2], g.nvars = F1.nvars := fun g hg => by
    rcases List.mem_singleton.mp hg with rfl; exact hF2Nv.trans hF1Nv.symm
  have hqRNv : qRab.nvars = F1.nvars + 1 := by rw [hF1Nv]; exact hqRabNv
  have hQsNv : ∀ q ∈ [q2], q.nvars = F1.nvars + 1 := fun q hq => by
    rcases List.mem_singleton.mp hq with rfl; rw [hF1Nv]; exact hq2Nv
  refine wp_mono ?_ (fun _ _ _ _ h => h) _ m
    (flintGroebner_nullstellensatz_sound hst har hnv56 rfl rfl (by decide) hGsNv hqRNv hQsNv
      hSc hm)
  rintro r m' ⟨st', ar', hrc, hst', hExtSt, har', hExtAr, hPost, hm'⟩
  refine ⟨st', ar', hrc, hst', hExtSt, har', hExtAr, fun h1 => ?_, hm'⟩
  obtain ⟨hValid, hComplex⟩ := hPost h1
  refine ⟨hValid, fun p hp => ?_⟩
  have hz := hComplex (realEnv3 p.1 p.2.1 p.2.2) (fun g hg => by
    have hEq : g = F2 := List.mem_singleton.mp hg
    rw [hEq]
    exact (evalMpolyC_realEnv3_eq_zero_iff F2 p.1 p.2.1 p.2.2).mpr hp)
  exact (evalMpolyC_realEnv3_eq_zero_iff F1 p.1 p.2.1 p.2.2).mp hz

/-- **Closed-Module WP Soundness (`fmpz_mpoly_divrem_ideal_q` → `ℝ³` Zero-Locus Equivalence):**
running `fmpz_mpoly_divrem_ideal_q` in `flintGroebnerModEnv` (`94` fns, `0` externs, `<= std3`) on
`3`-var `F` and `Gs` (`rc = 1#64`) certifies `∃ Qs, mpolyDivremIdealQSpec d Qs Rem F Gs` and exact
real-space equivalence `ZeroLocusR3 F p ↔ ZeroLocusR3 Rem p` on `CommonZeroLocusR3 Gs p` (and
when `IsGroebnerBasis Gs 3`, `InIdealQ Gs F ↔ Rem = mpolyZero 3`). -/
theorem flintGroebner_divrem_ideal_q_R3_sound
    {ctxPtr scPtr rPtr fPtr gensPtr ngens : BitVec 64} {st : PoolState} {ar : ArenaState}
    {F : FmpzMpoly} {Gs : List FmpzMpoly} {wSc : BitVec 64} {dRem : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hFNv : F.nvars = 3)
    (hGsLen : Gs.length = ngens.toNat) (hGsNv : ∀ g ∈ Gs, g.nvars = 3)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ Spec.optCell64 scPtr wSc ⋆
      WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt st fPtr F ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m) :
    Func.wp flintGroebnerModEnv fmpz_mpoly_divrem_ideal_q.body
      (ctxPtr, scPtr, rPtr, fPtr, gensPtr, ngens, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState) (d : Int) (Rem : FmpzMpoly)
        (dRem' : BitVec 64 → Prop),
        (r.1 = 0#64 ∨ r.1 = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar' ∧
        (r.1 = 1#64 →
          (∃ Qs : List FmpzMpoly, mpolyDivremIdealQSpec d Qs Rem F Gs) ∧
          (∀ p : CReal × CReal × CReal, CommonZeroLocusR3 Gs p →
            (ZeroLocusR3 F p ↔ ZeroLocusR3 Rem p)) ∧
          (IsGroebnerBasis Gs 3 → (InIdealQ Gs F ↔ Rem = mpolyZero 3)) ∧
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ optScaleOutAt st' scPtr d ⋆
           WithDom (FmpzMpolyAt st' rPtr Rem) dRem' ⋆ FmpzMpolyAt st' fPtr F ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m') ∧
        (r.1 = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ Spec.optCell64 scPtr wSc ⋆
           WithDom (FmpzMpolySlot rPtr) dRem' ⋆ FmpzMpolyAt st' fPtr F ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m'))
      (fun _ _ _ _ => False) := by
  have hCanF : mpolyIsCanonical F := by
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hm
    obtain ⟨m2, _, _, _, hm2, _⟩ := sep_iff.mp hm1
    obtain ⟨_, mF, _, _, _, hFAt⟩ := sep_iff.mp hm2
    exact fmpzMpolyAt_canon_loc hFAt
  have hnv56 : F.nvars < 2 ^ 56 := by rw [hFNv]; decide
  have hGsNvF : ∀ g ∈ Gs, g.nvars = F.nvars := fun g hg => (hGsNv g hg).trans hFNv.symm
  refine wp_mono ?_ (fun _ _ _ _ h => h) _ m
    (flintGroebner_divrem_ideal_q_sound hst har hnv56 hGsLen hGsNvF hm)
  rintro r m' ⟨st', ar', d, Rem, dRem', hrc, hst', hExtSt, har', hExtAr, hPost1, hPost0⟩
  refine ⟨st', ar', d, Rem, dRem', hrc, hst', hExtSt, har', hExtAr, fun h1 => ?_, hPost0⟩
  obtain ⟨⟨Qs, hDiv, _⟩, hComplex, hm'⟩ := hPost1 h1
  refine ⟨⟨Qs, hDiv⟩, fun p hp => ?_, fun hGB => ?_, hm'⟩
  · have hEqC := hComplex (realEnv3 p.1 p.2.1 p.2.2)
      (fun g hg => (evalMpolyC_realEnv3_eq_zero_iff g p.1 p.2.1 p.2.2).mpr (hp g hg))
    exact (evalMpolyC_realEnv3_eq_zero_iff F p.1 p.2.1 p.2.2).symm.trans
      (hEqC.trans (evalMpolyC_realEnv3_eq_zero_iff Rem p.1 p.2.1 p.2.2))
  · exact groebner_ideal_mem_iff_rem_zero Gs 3 d Qs Rem F hGB hFNv hCanF hDiv

/-- **Closed-Module WP Soundness (`fmpz_mpoly_buchberger` → `ℝ³` Complete Incidence &
Disjointness):** running `fmpz_mpoly_buchberger` in `flintGroebnerModEnv` (`94` fns, `0` externs,
`<= std3`) on `3`-var surface system `InGs` (`rc = 1#64`) certifies that `OutGs` is a complete
Gröbner basis for `InGs` (`IdealEquivQ InGs OutGs ∧ IsGroebnerBasis OutGs 3`) such that for any
canonical `3`-var `F` and any division remainder `Rem` of `F` modulo `OutGs`:
* `InIdealQ InGs F ↔ Rem = mpolyZero 3`
* `Rem = mpolyZero 3 → ∀ p, CommonZeroLocusR3 InGs p → ZeroLocusR3 F p`
* and for `F = mpolyOne 3`, `Rem = mpolyZero 3 → ¬ ∃ p, CommonZeroLocusR3 InGs p`. -/
theorem flintGroebner_buchberger_incidence_R3_sound
    {ctxPtr outPtr outLenPtr inPtr inLen maxGens : BitVec 64} {st : PoolState} {ar : ArenaState}
    {InGs : List FmpzMpoly} {wLen : BitVec 64} {dOut : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf)
    (hInLen : InGs.length = inLen.toNat) (hMax56 : maxGens.toNat < 2 ^ 56)
    (hInNv : ∀ g ∈ InGs, g.nvars = 3)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆
      WithDom (FmpzMpolySlotsAt outPtr maxGens.toNat) dOut ⋆
      cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st inPtr InGs ⋆ R) m) :
    Func.wp flintGroebnerModEnv fmpz_mpoly_buchberger.body
      (ctxPtr, outPtr, outLenPtr, inPtr, inLen, maxGens, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState) (OutGs : List FmpzMpoly)
        (dOut' : BitVec 64 → Prop),
        (r.1 = 0#64 ∨ r.1 = 1#64 ∨ r.1 = 2#64) ∧
        st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar' ∧
        ((r.1 = 1#64 ∨ r.1 = 2#64) →
          OutGs.length ≤ maxGens.toNat ∧
          (∀ g ∈ OutGs, g.nvars = 3 ∧ g.terms ≠ []) ∧
          IdealEquivQ InGs OutGs ∧
          (r.1 = 1#64 →
            IdealEquivQ InGs OutGs ∧
            IsGroebnerBasis OutGs 3 ∧
            (∀ (F Rem : FmpzMpoly) (d : Int) (qs : List FmpzMpoly),
              F.nvars = 3 → mpolyIsCanonical F →
              mpolyDivremIdealQSpec d qs Rem F OutGs →
              (InIdealQ InGs F ↔ Rem = mpolyZero 3) ∧
              (Rem = mpolyZero 3 → ∀ p : CReal × CReal × CReal,
                CommonZeroLocusR3 InGs p → ZeroLocusR3 F p)) ∧
            (∀ (Rem : FmpzMpoly) (d : Int) (qs : List FmpzMpoly),
              mpolyDivremIdealQSpec d qs Rem (mpolyOne 3) OutGs →
              Rem = mpolyZero 3 →
              ¬ ∃ p : CReal × CReal × CReal, CommonZeroLocusR3 InGs p)) ∧
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           WithDom (FmpzMpolyArrayAt st' outPtr OutGs ⋆
             FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length))
               (maxGens.toNat - OutGs.length)) dOut' ⋆
           cell64 outLenPtr (BitVec.ofNat 64 OutGs.length) ⋆
           FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m') ∧
        (r.1 = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           WithDom (FmpzMpolySlotsAt outPtr maxGens.toNat) dOut' ⋆
           cell64 outLenPtr wLen ⋆
           FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m'))
      (fun _ _ _ _ => False) := by
  have hInCan : ∀ g ∈ InGs, g.nvars = 3 ∧ mpolyIsCanonical g := by
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hm
    obtain ⟨_, mIn, _, _, _, hInArr⟩ := sep_iff.mp hm1
    have hCan := fmpzMpolyArrayAt_canon_loc hInArr
    exact fun g hg => ⟨hInNv g hg, hCan g hg⟩
  refine wp_mono ?_ (fun _ _ _ _ h => h) _ m
    (flintGroebner_buchberger_sound hst har (by decide) hInLen hMax56 hInNv hm)
  rintro r m' ⟨st', ar', OutGs, dOut', hrc, hst', hExtSt, har', hExtAr, hPost12, hPost0⟩
  refine ⟨st', ar', OutGs, dOut', hrc, hst', hExtSt, har', hExtAr, fun h12 => ?_, hPost0⟩
  obtain ⟨hLen, hInv, hEq, hGB1, hm'⟩ := hPost12 h12
  refine ⟨hLen, hInv, hEq, fun h1 => ?_, hm'⟩
  obtain ⟨hEq1, hGB⟩ := hGB1 h1
  refine ⟨hEq1, hGB, ?_, ?_⟩
  · intro F Rem d qs hFNv hFCan hDiv
    exact curve_surface_incidence_R3_of_buchberger InGs OutGs d qs Rem F hInCan ⟨hFNv, hFCan⟩
      hEq1 hGB hDiv
  · intro Rem d qs hDiv hRem
    subst hRem
    exact surface_pair_disjoint_R3_of_buchberger_one InGs OutGs d qs hInCan hEq1 hGB hDiv

#assert_std3 evalMpolyC_realEnvN_imag_zero
#assert_std3 evalMpolyC_realEnvN_eq_zero_iff
#assert_std3 evalMpolyC_realEnv3_eq_zero_iff
#assert_std3 evalMpolyRN_one
#assert_std3 evalMpolyRN_zero
#assert_std3 evalMpolyR3_one
#assert_std3 evalMpolyR3_zero
#assert_std3 inIdealQ_of_idealSubsetQ
#assert_std3 inIdealQ_iff_of_idealEquivQ
#assert_std3 commonZeroLocusRN_iff_of_idealEquivQ
#assert_std3 commonZeroLocusR3_iff_of_idealEquivQ
#assert_std3 disjoint_RN_of_inIdealQ_one
#assert_std3 disjoint_R3_of_inIdealQ_one
#assert_std3 disjoint_RN_of_nullstellensatz_one
#assert_std3 disjoint_R3_of_nullstellensatz_one
#assert_std3 surface_inclusion_R3_of_nullstellensatz
#assert_std3 surface_inclusion_R3_of_idealMem
#assert_std3 surface_coincidence_R3_of_inclusions
#assert_std3 surface_coincidence_R3_of_nullstellensatz
#assert_std3 surface_coincidence_R3_of_idealMem
#assert_std3 surface_pair_disjoint_R3_of_buchberger_one
#assert_std3 curve_surface_incidence_R3_of_buchberger
#assert_std3 flintGroebner_ideal_mem_disjoint_R3_sound
#assert_std3 flintGroebner_nullstellensatz_disjoint_R3_sound
#assert_std3 flintGroebner_nullstellensatz_surface_inclusion_R3_sound
#assert_std3 flintGroebner_divrem_ideal_q_R3_sound
#assert_std3 flintGroebner_buchberger_incidence_R3_sound

end

end LeanQbe.T.Examples.Flint.Proofs
