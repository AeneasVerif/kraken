/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax
public import LeanQbe.T.Examples.BRep.Query.Ref.Semantics
public import LeanQbe.T.Examples.BRep.Query.Ref.Demos
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Query.Proofs.QueryExamples
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# `#validRange` IVT, Certified Root-Partition, & `TouchSet` Disjointness Bridge
  (`BRep/Query/Proofs/ValidRangeBridge.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `[M4]`-clean) algebraic-analytic bridge connecting
`Query.Ref` semantics with `Flint.Proofs.RealAlgebra` constructive bisection IVT,
certified real-root partitions matching `Flint.Spec.RealRootCertZ` /
`flint_vr_isolate_factors_i64`, and `SetDisjoint3` boundary separation:
1. `queryEvalZPolyReal_eq_flint` & Ref-level polynomial evaluation homomorphisms.
2. `polyProdList` & `evalZPolyReal_polyProdList_eq_zero_iff`: product-of-factors zero locus.
3. Rational density (`cReal_exists_rat_between`), constructive IVT over `CReal`
   (`evalZPolyReal_ivt`, `evalZPolyReal_ivt_rev`), and zero-free sign constancy
   (`evalZPolyReal_same_sign_of_no_zero`, `evalZPolyReal_same_neg_of_no_zero`).
4. Unconditional `BarrierOk` for polynomial sign-invariant predicates and positivity
   conjunctions (`barrierOk_of_sign_invariant`, `barrierOk_of_poly_pos_conj`).
5. Certified root-partition structure `RealRootPartition`, strict root ordering & rational
   cell-midpoint separation (`realRootPartition_strict_asc`,
   `realRootPartition_midpoint_in_cell`), and cell-wide `ValidAt` lifting across all cell
   shapes (`validRange_cell_iff_{empty,left,mid,right}`).
6. `TouchSet` / `TouchLineOf` / `TouchFaceOf` boundary-disjointness bridge
   (`touchSet_empty_of_boundary_disjoint`, `not_touchLineOf_of_boundary_disjoint`,
   `not_touchFaceOf_of_boundary_disjoint`), instantiated on `tightClearanceDemo`
   (`tightClearance_boxes_disjoint`, `tightClearance_no_touchFace`).
7. End-to-end Bracket `#validRange` instantiation (`bracket_realRootPartition` &
   `bracket_validRange_cells_complete`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Query.Ref

/-! ## 1. `Query.Ref.evalZPolyReal` ↔ `Flint.Proofs.evalZPolyReal` Bridge -/

/-- Exact equality between `Query.Ref.evalZPolyReal` and `Flint.Proofs.evalZPolyReal`.
Kept module-internal (`[M4]`-clean: `Flint.Proofs.RealAlgebra` is imported privately). -/
theorem queryEvalZPolyReal_eq_flint (p : FmpzPoly) (x : CReal) :
    Query.Ref.evalZPolyReal p x = Flint.Proofs.evalZPolyReal p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [Query.Ref.evalZPolyReal, Flint.Proofs.evalZPolyReal, evalRealPoly,
      List.map_cons] at ih ⊢
    rw [ih]

/-- Private bridge from `Query.Ref.evalZPolyReal` to `Flint.Proofs.evalQPolyReal`. -/
private theorem queryEvalZPolyReal_eq_evalQPolyReal (p : FmpzPoly) (x : CReal) :
    Query.Ref.evalZPolyReal p x = evalQPolyReal (p.map fun (c : Int) => (c : Rat)) x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [Query.Ref.evalZPolyReal, evalQPolyReal, evalRealPoly, List.map_cons] at ih ⊢
    rw [ih]

/-- Rational evaluation compatibility: `evalZPolyReal p (ofRat q) = ofRat (evalZPoly p q)`. -/
public theorem queryEvalZPolyReal_ofRat (p : FmpzPoly) (q : Rat) :
    Query.Ref.evalZPolyReal p (CReal.ofRat q) = CReal.ofRat (evalZPoly p q) := by
  rw [queryEvalZPolyReal_eq_flint, evalZPolyReal_ofRat]

/-- Normalization invariance of `Query.Ref.evalZPolyReal`. -/
public theorem queryEvalZPolyReal_normalise (p : FmpzPoly) (x : CReal) :
    Query.Ref.evalZPolyReal (zPolyNormalise p) x = Query.Ref.evalZPolyReal p x := by
  rw [queryEvalZPolyReal_eq_flint, queryEvalZPolyReal_eq_flint, evalZPolyReal_normalise]

/-- Negation homomorphism for `Query.Ref.evalZPolyReal`. -/
public theorem queryEvalZPolyReal_neg (p : FmpzPoly) (x : CReal) :
    Query.Ref.evalZPolyReal (zPolyNeg p) x = -Query.Ref.evalZPolyReal p x := by
  rw [queryEvalZPolyReal_eq_flint, queryEvalZPolyReal_eq_flint, evalZPolyReal_neg]

/-- Multiplication homomorphism for `Query.Ref.evalZPolyReal`. -/
public theorem queryEvalZPolyReal_mul (a b : FmpzPoly) (x : CReal) :
    Query.Ref.evalZPolyReal (zPolyMul a b) x =
      Query.Ref.evalZPolyReal a x * Query.Ref.evalZPolyReal b x := by
  rw [queryEvalZPolyReal_eq_flint, queryEvalZPolyReal_eq_flint, queryEvalZPolyReal_eq_flint,
    evalZPolyReal_mul]

/-! ## 2. Product of Integer Barrier Factors (`polyProdList`) -/

/-- Product `∏_{p ∈ polys} p` in `ℤ[x]` (`1` for the empty list). -/
@[expose] public def polyProdList : List FmpzPoly → FmpzPoly
  | [] => zPolyOne
  | p :: ps => zPolyMul p (polyProdList ps)

/-- Exact zero-locus equivalence between the product polynomial `polyProdList polys`
and the union of factor zero sets `PolyZeros polys`. -/
public theorem evalZPolyReal_polyProdList_eq_zero_iff (polys : List FmpzPoly) (x : CReal) :
    Query.Ref.evalZPolyReal (polyProdList polys) x = (0 : CReal) ↔ PolyZeros polys x := by
  induction polys with
  | nil =>
    constructor
    · intro h
      simp only [polyProdList, zPolyOne, Query.Ref.evalZPolyReal] at h
      have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
      rw [h1] at h
      have h10 : (1 : CReal) = (0 : CReal) := by grind
      exact absurd h10 CReal.one_ne_zero
    · rintro ⟨f, hf, _⟩
      exact absurd hf List.not_mem_nil
  | cons p ps ih =>
    simp only [polyProdList]
    rw [queryEvalZPolyReal_mul, CReal.mul_eq_zero_iff, ih]
    constructor
    · rintro (hp | ⟨f, hf, hfx⟩)
      · exact ⟨p, List.mem_cons_self, hp⟩
      · exact ⟨f, List.mem_cons_of_mem p hf, hfx⟩
    · rintro ⟨f, hf, hfx⟩
      rcases List.mem_cons.mp hf with rfl | hmem
      · exact Or.inl hfx
      · exact Or.inr ⟨f, hmem, hfx⟩

/-! ## 3. Rational Density & Constructive IVT Sign-Constancy Over `CReal` -/

/-- Auxiliary integer floor search on a finite range `[z, z + m)`. -/
private theorem cReal_exists_int_floor_aux :
    ∀ (m : Nat) (z : Int) (u : CReal),
      CReal.ofRat (z : Rat) ≤ u →
      u < CReal.ofRat ((z + (m : Int) : Int) : Rat) →
      ∃ k : Int, CReal.ofRat (k : Rat) ≤ u ∧ u < CReal.ofRat ((k + 1 : Int) : Rat)
  | 0, z, u, hlo, hhi => by
    have hz : ((z + (0 : Nat) : Int) : Rat) = (z : Rat) := by simp
    rw [hz] at hhi
    exact absurd hhi (by grind)
  | m + 1, z, u, hlo, hhi => by
    by_cases h1 : CReal.ofRat ((z + 1 : Int) : Rat) ≤ u
    · have hhi' : u < CReal.ofRat (((z + 1) + (m : Int) : Int) : Rat) := by
        have heq : (z + 1 : Int) + (m : Int) = z + ((m + 1 : Nat) : Int) := by omega
        rwa [heq]
      exact cReal_exists_int_floor_aux m (z + 1) u h1 hhi'
    · exact ⟨z, hlo, by grind⟩

/-- Every `u : CReal` admits an integer floor `k : Int` with `k ≤ u < k + 1`. -/
private theorem cReal_exists_int_floor (u : CReal) :
    ∃ k : Int, CReal.ofRat (k : Rat) ≤ u ∧ u < CReal.ofRat ((k + 1 : Int) : Rat) := by
  obtain ⟨m, hm⟩ := cReal_archimedean u
  obtain ⟨l, hl⟩ := cReal_archimedean (-u)
  let z : Int := -((l : Nat) : Int)
  have hlo : CReal.ofRat (z : Rat) ≤ u := by
    have hzl : CReal.ofRat (z : Rat) = -CReal.ofRat (l : Rat) := by
      dsimp only [z]
      rw [Rat.intCast_neg, Rat.intCast_natCast, CReal.ofRat_neg]
    rw [hzl]
    grind
  have hhi : u < CReal.ofRat ((z + ((l + m : Nat) : Int) : Int) : Rat) := by
    have heq : z + ((l + m : Nat) : Int) = ((m : Nat) : Int) := by dsimp only [z]; omega
    rw [heq, Rat.intCast_natCast]
    exact hm
  exact cReal_exists_int_floor_aux (l + m) z u hlo hhi

/-- Rational density in `CReal`: strictly between any `a < b` lies a rational `q`. -/
public theorem cReal_exists_rat_between {a b : CReal} (hab : a < b) :
    ∃ q : Rat, a < CReal.ofRat q ∧ CReal.ofRat q < b := by
  have hd : (0 : CReal) < b - a := by grind
  obtain ⟨n, hn⟩ := cReal_archimedean ((1 : CReal) / (b - a))
  let N : Nat := n + 1
  have hNpos : (0 : Rat) < (N : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
  have hNposR : (0 : CReal) < CReal.ofRat (N : Rat) :=
    (CReal.ofRat_lt_iff 0 (N : Rat)).mpr hNpos
  have hNgt : (1 : CReal) / (b - a) < CReal.ofRat (N : Rat) := by
    have hstep : CReal.ofRat (n : Rat) < CReal.ofRat (N : Rat) :=
      (CReal.ofRat_lt_iff (n : Rat) (N : Rat)).mpr
        (Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))
    grind
  have h1lt : (1 : CReal) < CReal.ofRat (N : Rat) * (b - a) := by
    have hmul := CReal.mul_lt_mul_of_pos_right hNgt hd
    have hcan : ((1 : CReal) / (b - a)) * (b - a) = (1 : CReal) := by
      rw [CReal.div_eq_mul_inv, CReal.one_mul, CReal.inv_mul_cancel hd.2.symm]
    rwa [hcan] at hmul
  let u : CReal := CReal.ofRat (N : Rat) * a
  obtain ⟨k, hku, huk1⟩ := cReal_exists_int_floor u
  let q : Rat := ((k + 1 : Int) : Rat) / (N : Rat)
  have hqN : CReal.ofRat q * CReal.ofRat (N : Rat) = CReal.ofRat ((k + 1 : Int) : Rat) := by
    rw [← CReal.ofRat_mul]
    dsimp only [q]
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hNpos)]
  have hlt1 : CReal.ofRat (N : Rat) * a < CReal.ofRat (N : Rat) * CReal.ofRat q := by
    rw [CReal.mul_comm (CReal.ofRat (N : Rat)) (CReal.ofRat q), hqN]
    exact huk1
  have hk1_eq : CReal.ofRat ((k + 1 : Int) : Rat) = CReal.ofRat (k : Rat) + (1 : CReal) := by
    rw [Rat.intCast_add, CReal.ofRat_add]; rfl
  have hlt2 : CReal.ofRat (N : Rat) * CReal.ofRat q < CReal.ofRat (N : Rat) * b := by
    rw [CReal.mul_comm (CReal.ofRat (N : Rat)) (CReal.ofRat q), hqN, hk1_eq]
    have hdist : CReal.ofRat (N : Rat) * (b - a) =
        CReal.ofRat (N : Rat) * b - CReal.ofRat (N : Rat) * a := CReal.mul_sub ..
    dsimp only [u] at hku
    grind
  have haq : a < CReal.ofRat q := by
    apply Classical.byContradiction; intro hle
    have hge : CReal.ofRat q ≤ a := by grind
    have hm := CReal.mul_le_mul_of_nonneg_left hge hNposR.1
    grind
  have hqb : CReal.ofRat q < b := by
    apply Classical.byContradiction; intro hle
    have hge : b ≤ CReal.ofRat q := by grind
    have hm := CReal.mul_le_mul_of_nonneg_left hge hNposR.1
    grind
  exact ⟨q, haq, hqb⟩

/-- Helper: minimum of two strictly positive `CReal`s. -/
private theorem cReal_exists_min_pos {x y : CReal}
    (hx : (0 : CReal) < x) (hy : (0 : CReal) < y) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ x ∧ r ≤ y := by
  rcases CReal.le_total x y with h | h
  · exact ⟨x, hx, CReal.le_refl x, h⟩
  · exact ⟨y, hy, h, CReal.le_refl y⟩

/-- **Constructive IVT over `CReal`** (`-` to `+`): if `a < b`, `f(a) < 0`, and `0 < f(b)`,
then `f` has an exact root `r ∈ [a, b]`. Combines rational density, `evalQPolyReal_lipschitz`,
and `poly_ivt_exists_root` from `Flint.Proofs.RealAlgebra`. -/
public theorem evalZPolyReal_ivt (f : FmpzPoly) {a b : CReal} (hab : a < b)
    (ha : Query.Ref.evalZPolyReal f a < (0 : CReal))
    (hb : (0 : CReal) < Query.Ref.evalZPolyReal f b) :
    ∃ r : CReal, a ≤ r ∧ r ≤ b ∧ Query.Ref.evalZPolyReal f r = (0 : CReal) := by
  let p : FmpqPoly := f.map fun (c : Int) => (c : Rat)
  have hpa : evalQPolyReal p a < (0 : CReal) := by
    rwa [← queryEvalZPolyReal_eq_evalQPolyReal]
  have hpb : (0 : CReal) < evalQPolyReal p b := by
    rwa [← queryEvalZPolyReal_eq_evalQPolyReal]
  let mid : CReal := (a + b) / (2 : CReal)
  have hmid_a : a < mid := by
    dsimp only [mid]
    have h2 : (0 : CReal) < (2 : CReal) := by grind
    have hsub : (0 : CReal) < (b - a) / (2 : CReal) := cReal_half_pos (by grind)
    have hcan : (2 : CReal) * (2 : CReal)⁻¹ = (1 : CReal) := CReal.mul_inv_cancel (by grind)
    have heq : (a + b) / (2 : CReal) - a = (b - a) / (2 : CReal) := by
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
      calc
        (a + b) * (2 : CReal)⁻¹ - a
            = (a + b) * (2 : CReal)⁻¹ - a * ((2 : CReal) * (2 : CReal)⁻¹) := by rw [hcan]; grind
        _ = (b - a) * (2 : CReal)⁻¹ := by grind
    grind
  have hmid_b : mid < b := by
    dsimp only [mid]
    have hsub : (0 : CReal) < (b - a) / (2 : CReal) := cReal_half_pos (by grind)
    have hcan : (2 : CReal) * (2 : CReal)⁻¹ = (1 : CReal) := CReal.mul_inv_cancel (by grind)
    have heq : b - (a + b) / (2 : CReal) = (b - a) / (2 : CReal) := by
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
      calc
        b - (a + b) * (2 : CReal)⁻¹
            = b * ((2 : CReal) * (2 : CReal)⁻¹) - (a + b) * (2 : CReal)⁻¹ := by rw [hcan]; grind
        _ = (b - a) * (2 : CReal)⁻¹ := by grind
    grind
  obtain ⟨n1, hn1⟩ := cReal_archimedean (-a)
  obtain ⟨n2, hn2⟩ := cReal_archimedean b
  let M : Rat := ((max n1 n2 : Nat) : Rat)
  have hM : (0 : Rat) ≤ M := Rat.natCast_nonneg
  have haM_lo : CReal.ofRat (-M) ≤ a := by
    have hle : (n1 : Rat) ≤ M := Rat.natCast_le_natCast.mpr (Nat.le_max_left n1 n2)
    have h1 : CReal.ofRat (n1 : Rat) ≤ CReal.ofRat M := (CReal.ofRat_le_iff _ _).mpr hle
    rw [CReal.ofRat_neg]
    grind
  have hbM_hi : b ≤ CReal.ofRat M := by
    have hle : (n2 : Rat) ≤ M := Rat.natCast_le_natCast.mpr (Nat.le_max_right n1 n2)
    have h1 : CReal.ofRat (n2 : Rat) ≤ CReal.ofRat M := (CReal.ofRat_le_iff _ _).mpr hle
    grind
  have hInM : ∀ x : CReal, a ≤ x → x ≤ b → CReal.ofRat (-M) ≤ x ∧ x ≤ CReal.ofRat M :=
    fun x hax hxb => ⟨CReal.le_trans haM_lo hax, CReal.le_trans hxb hbM_hi⟩
  let L : Rat := max 1 (qPolyLip p M)
  have hLpos : (0 : Rat) < L := by dsimp only [L]; grind
  have hLposR : (0 : CReal) < CReal.ofRat L := (CReal.ofRat_lt_iff 0 L).mpr hLpos
  have hLge : qPolyLip p M ≤ L := by dsimp only [L]; grind
  have hεa_val : (0 : CReal) < (-evalQPolyReal p a) / CReal.ofRat L :=
    cReal_div_pos (by grind) hLposR
  obtain ⟨εa, hεa_pos, hεa_mid, hεa_lip⟩ :=
    cReal_exists_min_pos (show (0 : CReal) < mid - a by grind) hεa_val
  obtain ⟨δa, hδa_posR, hδa_lt⟩ := cReal_exists_rat_between hεa_pos
  have hδa_pos : (0 : Rat) < δa := (CReal.ofRat_lt_iff 0 δa).mp hδa_posR
  obtain ⟨qa, hqa_lo, hqa_hi⟩ :=
    cReal_exists_rat_between (show a < a + CReal.ofRat δa by grind)
  have hqa_lt_mid : CReal.ofRat qa < mid := by grind
  have hqaM := hInM (CReal.ofRat qa) hqa_lo.1 (CReal.le_trans hqa_lt_mid.1 hmid_b.1)
  have haM := hInM a (CReal.le_refl a) hab.1
  have hda : CReal.ofRat (-δa) ≤ CReal.ofRat qa - a ∧ CReal.ofRat qa - a ≤ CReal.ofRat δa := by
    rw [CReal.ofRat_neg]; grind
  have hlip_a := (evalQPolyReal_lipschitz p hM (Rat.le_of_lt hδa_pos) hqaM haM hda).2
  have hLδa_lt : CReal.ofRat (qPolyLip p M * δa) < -evalQPolyReal p a := by
    have h1 : qPolyLip p M * δa ≤ L * δa :=
      Rat.mul_le_mul_of_nonneg_right hLge (Rat.le_of_lt hδa_pos)
    have h2 : CReal.ofRat (qPolyLip p M * δa) ≤ CReal.ofRat L * CReal.ofRat δa := by
      rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr h1
    have h3 : CReal.ofRat L * CReal.ofRat δa < CReal.ofRat L * εa :=
      CReal.mul_lt_mul_of_pos_left hδa_lt hLposR
    have h4 : CReal.ofRat L * εa ≤ -evalQPolyReal p a := by
      rw [CReal.mul_comm]
      exact (cReal_le_div_iff hLposR).mp hεa_lip
    grind
  have hqa_neg : evalQPoly p qa ≤ 0 := by
    have hlt0 : evalQPolyReal p (CReal.ofRat qa) < (0 : CReal) := by grind
    rw [evalQPolyReal_ofRat] at hlt0
    exact Rat.le_of_lt ((CReal.ofRat_lt_iff _ 0).mp hlt0)
  have hεb_val : (0 : CReal) < evalQPolyReal p b / CReal.ofRat L :=
    cReal_div_pos hpb hLposR
  obtain ⟨εb, hεb_pos, hεb_mid, hεb_lip⟩ :=
    cReal_exists_min_pos (show (0 : CReal) < b - mid by grind) hεb_val
  obtain ⟨δb, hδb_posR, hδb_lt⟩ := cReal_exists_rat_between hεb_pos
  have hδb_pos : (0 : Rat) < δb := (CReal.ofRat_lt_iff 0 δb).mp hδb_posR
  obtain ⟨qb, hqb_lo, hqb_hi⟩ :=
    cReal_exists_rat_between (show b - CReal.ofRat δb < b by grind)
  have hmid_lt_qb : mid < CReal.ofRat qb := by grind
  have hqbM := hInM (CReal.ofRat qb) (CReal.le_trans hmid_a.1 hmid_lt_qb.1) hqb_hi.1
  have hbM := hInM b hab.1 (CReal.le_refl b)
  have hdb : CReal.ofRat (-δb) ≤ b - CReal.ofRat qb ∧ b - CReal.ofRat qb ≤ CReal.ofRat δb := by
    rw [CReal.ofRat_neg]; grind
  have hlip_b := (evalQPolyReal_lipschitz p hM (Rat.le_of_lt hδb_pos) hbM hqbM hdb).2
  have hLδb_lt : CReal.ofRat (qPolyLip p M * δb) < evalQPolyReal p b := by
    have h1 : qPolyLip p M * δb ≤ L * δb :=
      Rat.mul_le_mul_of_nonneg_right hLge (Rat.le_of_lt hδb_pos)
    have h2 : CReal.ofRat (qPolyLip p M * δb) ≤ CReal.ofRat L * CReal.ofRat δb := by
      rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr h1
    have h3 : CReal.ofRat L * CReal.ofRat δb < CReal.ofRat L * εb :=
      CReal.mul_lt_mul_of_pos_left hδb_lt hLposR
    have h4 : CReal.ofRat L * εb ≤ evalQPolyReal p b := by
      rw [CReal.mul_comm]
      exact (cReal_le_div_iff hLposR).mp hεb_lip
    grind
  have hqb_pos : 0 ≤ evalQPoly p qb := by
    have hgt0 : (0 : CReal) < evalQPolyReal p (CReal.ofRat qb) := by grind
    rw [evalQPolyReal_ofRat] at hgt0
    exact Rat.le_of_lt ((CReal.ofRat_lt_iff 0 _).mp hgt0)
  have hqa_lt_qb : qa < qb := (CReal.ofRat_lt_iff qa qb).mp (by grind)
  obtain ⟨r, hqa_r, hr_qb, hroot⟩ := poly_ivt_exists_root p hqa_lt_qb hqa_neg hqb_pos
  refine ⟨r, CReal.le_trans hqa_lo.1 hqa_r, CReal.le_trans hr_qb hqb_hi.1, ?_⟩
  rw [queryEvalZPolyReal_eq_evalQPolyReal]
  exact hroot

/-- Symmetric constructive IVT over `CReal` (`+` to `-`). -/
public theorem evalZPolyReal_ivt_rev (f : FmpzPoly) {a b : CReal} (hab : a < b)
    (ha : (0 : CReal) < Query.Ref.evalZPolyReal f a)
    (hb : Query.Ref.evalZPolyReal f b < (0 : CReal)) :
    ∃ r : CReal, a ≤ r ∧ r ≤ b ∧ Query.Ref.evalZPolyReal f r = (0 : CReal) := by
  have ha' : Query.Ref.evalZPolyReal (zPolyNeg f) a < (0 : CReal) := by
    rw [queryEvalZPolyReal_neg]; grind
  have hb' : (0 : CReal) < Query.Ref.evalZPolyReal (zPolyNeg f) b := by
    rw [queryEvalZPolyReal_neg]; grind
  obtain ⟨r, har, hrb, hroot⟩ := evalZPolyReal_ivt (zPolyNeg f) hab ha' hb'
  rw [queryEvalZPolyReal_neg] at hroot
  exact ⟨r, har, hrb, by grind⟩

/-- Zero-free positivity constancy: if `f` has no real root in `[a, b]`, then
`0 < f(a) ↔ 0 < f(b)`. -/
public theorem evalZPolyReal_same_sign_of_no_zero (f : FmpzPoly) {a b : CReal} (hab : a < b)
    (hno : ∀ x : CReal, a ≤ x → x ≤ b → Query.Ref.evalZPolyReal f x ≠ (0 : CReal)) :
    ((0 : CReal) < Query.Ref.evalZPolyReal f a ↔ (0 : CReal) < Query.Ref.evalZPolyReal f b) := by
  constructor
  · intro hfa
    apply Classical.byContradiction; intro hnb
    have hfb_ne : Query.Ref.evalZPolyReal f b ≠ (0 : CReal) := hno b hab.1 (CReal.le_refl b)
    have hfb_lt : Query.Ref.evalZPolyReal f b < (0 : CReal) := by grind
    obtain ⟨r, har, hrb, hroot⟩ := evalZPolyReal_ivt_rev f hab hfa hfb_lt
    exact hno r har hrb hroot
  · intro hfb
    apply Classical.byContradiction; intro hna
    have hfa_ne : Query.Ref.evalZPolyReal f a ≠ (0 : CReal) := hno a (CReal.le_refl a) hab.1
    have hfa_lt : Query.Ref.evalZPolyReal f a < (0 : CReal) := by grind
    obtain ⟨r, har, hrb, hroot⟩ := evalZPolyReal_ivt f hab hfa_lt hfb
    exact hno r har hrb hroot

/-- Zero-free negativity constancy: if `f` has no real root in `[a, b]`, then
`f(a) < 0 ↔ f(b) < 0`. -/
public theorem evalZPolyReal_same_neg_of_no_zero (f : FmpzPoly) {a b : CReal} (hab : a < b)
    (hno : ∀ x : CReal, a ≤ x → x ≤ b → Query.Ref.evalZPolyReal f x ≠ (0 : CReal)) :
    (Query.Ref.evalZPolyReal f a < (0 : CReal) ↔ Query.Ref.evalZPolyReal f b < (0 : CReal)) := by
  have hno_neg : ∀ x : CReal, a ≤ x → x ≤ b →
      Query.Ref.evalZPolyReal (zPolyNeg f) x ≠ (0 : CReal) := by
    intro x hax hxb h0
    rw [queryEvalZPolyReal_neg] at h0
    exact hno x hax hxb (by grind)
  have hpos := evalZPolyReal_same_sign_of_no_zero (zPolyNeg f) hab hno_neg
  rw [queryEvalZPolyReal_neg, queryEvalZPolyReal_neg] at hpos
  constructor <;> intro h <;> grind

/-! ## 4. Unconditional `BarrierOk` From Sign-Invariance & Positivity Conjunctions -/

/-- **General Unconditional `BarrierOk`**: any parametric program whose validity depends
only on the strict signs of the barrier polynomials `polys` satisfies `BarrierOk polys prog`
unconditionally by constructive IVT. -/
public theorem barrierOk_of_sign_invariant
    (polys : List FmpzPoly) (prog : CReal → GExpr GTy.denote .set)
    (hInv : ∀ a b : CReal,
      (∀ f ∈ polys,
        Query.Ref.evalZPolyReal f a ≠ (0 : CReal) ∧
        Query.Ref.evalZPolyReal f b ≠ (0 : CReal) ∧
        ((0 : CReal) < Query.Ref.evalZPolyReal f a ↔
         (0 : CReal) < Query.Ref.evalZPolyReal f b) ∧
        (Query.Ref.evalZPolyReal f a < (0 : CReal) ↔
         Query.Ref.evalZPolyReal f b < (0 : CReal))) →
      (ValidAt prog a ↔ ValidAt prog b)) :
    BarrierOk polys prog := by
  intro a b hab hno
  apply hInv a b
  intro f hf
  have hno_f : ∀ x : CReal, a ≤ x → x ≤ b → Query.Ref.evalZPolyReal f x ≠ (0 : CReal) :=
    fun x hax hxb h0 => hno x hax hxb ⟨f, hf, h0⟩
  exact ⟨hno_f a (CReal.le_refl a) hab.1,
         hno_f b hab.1 (CReal.le_refl b),
         evalZPolyReal_same_sign_of_no_zero f hab hno_f,
         evalZPolyReal_same_neg_of_no_zero f hab hno_f⟩

/-- **Unconditional `BarrierOk` for Polynomial Positivity Conjunctions**:
if `ValidAt prog p ↔ ∀ f ∈ polys, 0 < f(p)`, then `BarrierOk polys prog` holds unconditionally. -/
public theorem barrierOk_of_poly_pos_conj
    (polys : List FmpzPoly) (prog : CReal → GExpr GTy.denote .set)
    (hChar : ∀ p : CReal,
      ValidAt prog p ↔ ∀ f ∈ polys, (0 : CReal) < Query.Ref.evalZPolyReal f p) :
    BarrierOk polys prog := by
  apply barrierOk_of_sign_invariant polys prog
  intro a b hSigns
  rw [hChar a, hChar b]
  constructor
  · intro ha f hf
    exact (hSigns f hf).2.2.1.mp (ha f hf)
  · intro hb f hf
    exact (hSigns f hf).2.2.1.mpr (hb f hf)

/-! ## 5. Certified Real-Root Partition (`RealRootPartition`) & Cell-Wide `ValidAt` Lifting -/

/-- Certified strictly-bracketed ascending partition of all real roots of `B : FmpzPoly`,
matching `Flint.Spec.RealRootCertZ` and `flint_vr_isolate_factors_i64`. -/
public structure RealRootPartition
    (B : FmpzPoly) (ivals : List (Rat × Rat)) (roots : List CReal) : Prop where
  len_eq : ivals.length = roots.length
  is_root : ∀ (i : Nat) (hr : i < roots.length),
    Query.Ref.evalZPolyReal B (roots[i]'hr) = (0 : CReal)
  bracket : ∀ (i : Nat) (hi : i < ivals.length) (hr : i < roots.length),
    CReal.ofRat (ivals[i]'hi).1 < roots[i]'hr ∧
    roots[i]'hr < CReal.ofRat (ivals[i]'hi).2
  disjoint_asc : ∀ (i j : Nat) (hi : i < ivals.length) (hj : j < ivals.length),
    i < j → (ivals[i]'hi).2 < (ivals[j]'hj).1
  complete : ∀ x : CReal, Query.Ref.evalZPolyReal B x = (0 : CReal) →
    ∃ (i : Nat) (hi : i < roots.length), roots[i]'hi = x

/-- Roots in a `RealRootPartition` are strictly ascending. -/
public theorem realRootPartition_strict_asc
    {B : FmpzPoly} {ivals : List (Rat × Rat)} {roots : List CReal}
    (hPart : RealRootPartition B ivals roots)
    {i j : Nat} (hi : i < roots.length) (hj : j < roots.length) (hij : i < j) :
    roots[i]'hi < roots[j]'hj := by
  have hi' : i < ivals.length := hPart.len_eq.symm ▸ hi
  have hj' : j < ivals.length := hPart.len_eq.symm ▸ hj
  have hbi := (hPart.bracket i hi' hi).2
  have hbj := (hPart.bracket j hj' hj).1
  have hsep : CReal.ofRat (ivals[i]'hi').2 < CReal.ofRat (ivals[j]'hj').1 :=
    (CReal.ofRat_lt_iff _ _).mpr (hPart.disjoint_asc i j hi' hj' hij)
  grind

/-- The rational midpoint `((ivals[i]).2 + (ivals[i+1]).1) / 2` lies strictly inside the open
cell `(roots[i], roots[i+1])`. -/
public theorem realRootPartition_midpoint_in_cell
    {B : FmpzPoly} {ivals : List (Rat × Rat)} {roots : List CReal}
    (hPart : RealRootPartition B ivals roots)
    {i : Nat} (hi0 : i < ivals.length) (hi1 : i + 1 < ivals.length) :
    let mid : Rat := ((ivals[i]'hi0).2 + (ivals[i + 1]'hi1).1) / 2
    roots[i]'(hPart.len_eq ▸ hi0) < CReal.ofRat mid ∧
    CReal.ofRat mid < roots[i + 1]'(hPart.len_eq ▸ hi1) := by
  intro mid
  have hsep : (ivals[i]'hi0).2 < (ivals[i + 1]'hi1).1 :=
    hPart.disjoint_asc i (i + 1) hi0 hi1 (Nat.lt_succ_self i)
  have hmid_lo : (ivals[i]'hi0).2 < mid := by dsimp only [mid]; grind
  have hmid_hi : mid < (ivals[i + 1]'hi1).1 := by dsimp only [mid]; grind
  have hloR : CReal.ofRat (ivals[i]'hi0).2 < CReal.ofRat mid :=
    (CReal.ofRat_lt_iff _ _).mpr hmid_lo
  have hhiR : CReal.ofRat mid < CReal.ofRat (ivals[i + 1]'hi1).1 :=
    (CReal.ofRat_lt_iff _ _).mpr hmid_hi
  have hbi := (hPart.bracket i hi0 (hPart.len_eq ▸ hi0)).2
  have hbj := (hPart.bracket (i + 1) hi1 (hPart.len_eq ▸ hi1)).1
  exact ⟨by grind, by grind⟩

/-- Helper: lift `BarrierOk` between two points `p, q` given zero-freeness on both orderings. -/
private theorem validAt_iff_of_no_zero_between
    {polys : List FmpzPoly} {prog : CReal → GExpr GTy.denote .set}
    (hB : BarrierOk polys prog) {p q : CReal}
    (hNoPQ : p < q → ∀ x : CReal, p ≤ x → x ≤ q → ¬ PolyZeros polys x)
    (hNoQP : q < p → ∀ x : CReal, q ≤ x → x ≤ p → ¬ PolyZeros polys x) :
    ValidAt prog p ↔ ValidAt prog q := by
  rcases CReal.le_total p q with hle | hge
  · by_cases heq : p = q
    · rw [heq]
    · have hlt : p < q := ⟨hle, heq⟩
      exact hB p q hlt (hNoPQ hlt)
  · by_cases heq : q = p
    · rw [← heq]
    · have hlt : q < p := ⟨hge, heq⟩
      exact (hB q p hlt (hNoQP hlt)).symm

/-- **0-root cell soundness**: when `polyProdList polys` has no real roots, a single rational
sample `q` decides `ValidAt prog p` for EVERY `p : CReal`. -/
public theorem validRange_cell_iff_empty
    (polys : List FmpzPoly) (prog : CReal → GExpr GTy.denote .set)
    (hB : BarrierOk polys prog)
    (hPart : RealRootPartition (polyProdList polys) [] [])
    (q : Rat) :
    ∀ p : CReal, ValidAt prog p ↔ ValidAt prog (CReal.ofRat q) := by
  have hNoZero : ∀ x : CReal, ¬ PolyZeros polys x := by
    intro x hzero
    have hprod := (evalZPolyReal_polyProdList_eq_zero_iff polys x).mpr hzero
    obtain ⟨i, hi, _⟩ := hPart.complete x hprod
    exact Nat.not_lt_zero i hi
  intro p
  exact validAt_iff_of_no_zero_between hB (fun _ x _ _ => hNoZero x) (fun _ x _ _ => hNoZero x)

/-- **Leftmost unbounded cell soundness `(-∞, roots[0])`**: any rational sample
`q ≤ (ivals[0]).1` decides `ValidAt prog p` for every `p < roots[0]`. -/
public theorem validRange_cell_iff_left
    (polys : List FmpzPoly) (prog : CReal → GExpr GTy.denote .set)
    (hB : BarrierOk polys prog)
    {ivals : List (Rat × Rat)} {roots : List CReal}
    (hPart : RealRootPartition (polyProdList polys) ivals roots)
    (h0 : 0 < ivals.length)
    (q : Rat) (hq : q ≤ (ivals[0]'h0).1) :
    ∀ p : CReal, p < roots[0]'(hPart.len_eq ▸ h0) →
      (ValidAt prog p ↔ ValidAt prog (CReal.ofRat q)) := by
  have hr0 : 0 < roots.length := hPart.len_eq ▸ h0
  have hNoZero : ∀ x : CReal, x < roots[0]'hr0 → ¬ PolyZeros polys x := by
    intro x hlt hzero
    have hprod := (evalZPolyReal_polyProdList_eq_zero_iff polys x).mpr hzero
    obtain ⟨k, hk, hkx⟩ := hPart.complete x hprod
    by_cases hk0 : k = 0
    · subst hk0; rw [hkx] at hlt; exact hlt.2 rfl
    · have hlt_r := realRootPartition_strict_asc hPart hr0 hk (Nat.pos_of_ne_zero hk0)
      rw [hkx] at hlt_r; grind
  have hqR : CReal.ofRat q < roots[0]'hr0 := by
    have hle : CReal.ofRat q ≤ CReal.ofRat (ivals[0]'h0).1 := (CReal.ofRat_le_iff _ _).mpr hq
    have hbr := (hPart.bracket 0 h0 hr0).1
    grind
  intro p hp
  exact validAt_iff_of_no_zero_between hB
    (fun _ x _ hxq => hNoZero x (by grind))
    (fun _ x _ hxp => hNoZero x (by grind))

/-- **Interior bounded cell soundness `(roots[i], roots[i+1])`**: any rational sample `q`
with `(ivals[i]).2 ≤ q ≤ (ivals[i+1]).1` decides `ValidAt prog p` for all
`p ∈ (roots[i], roots[i+1])`. -/
public theorem validRange_cell_iff_mid
    (polys : List FmpzPoly) (prog : CReal → GExpr GTy.denote .set)
    (hB : BarrierOk polys prog)
    {ivals : List (Rat × Rat)} {roots : List CReal}
    (hPart : RealRootPartition (polyProdList polys) ivals roots)
    {i : Nat} (hi0 : i < ivals.length) (hi1 : i + 1 < ivals.length)
    (q : Rat) (hqLo : (ivals[i]'hi0).2 ≤ q) (hqHi : q ≤ (ivals[i + 1]'hi1).1) :
    ∀ p : CReal,
      roots[i]'(hPart.len_eq ▸ hi0) < p →
      p < roots[i + 1]'(hPart.len_eq ▸ hi1) →
      (ValidAt prog p ↔ ValidAt prog (CReal.ofRat q)) := by
  have hr0 : i < roots.length := hPart.len_eq ▸ hi0
  have hr1 : i + 1 < roots.length := hPart.len_eq ▸ hi1
  have hab : roots[i]'hr0 < roots[i + 1]'hr1 :=
    realRootPartition_strict_asc hPart hr0 hr1 (Nat.lt_succ_self i)
  have hNoZero : ∀ x : CReal, roots[i]'hr0 < x → x < roots[i + 1]'hr1 → ¬ PolyZeros polys x := by
    intro x hlo hhi hzero
    have hprod := (evalZPolyReal_polyProdList_eq_zero_iff polys x).mpr hzero
    obtain ⟨k, hk, hkx⟩ := hPart.complete x hprod
    by_cases hki : k < i
    · have hlt := realRootPartition_strict_asc hPart hk hr0 hki
      rw [hkx] at hlt; grind
    · by_cases hkeq : k = i
      · subst hkeq; rw [hkx] at hlo; exact hlo.2 rfl
      · by_cases hk1 : k = i + 1
        · subst hk1; rw [hkx] at hhi; exact hhi.2 rfl
        · have hgt : i + 1 < k := by omega
          have hlt := realRootPartition_strict_asc hPart hr1 hk hgt
          rw [hkx] at hlt; grind
  have hqa : roots[i]'hr0 < CReal.ofRat q := by
    have hbr := (hPart.bracket i hi0 hr0).2
    have hle : CReal.ofRat (ivals[i]'hi0).2 ≤ CReal.ofRat q := (CReal.ofRat_le_iff _ _).mpr hqLo
    grind
  have hqb : CReal.ofRat q < roots[i + 1]'hr1 := by
    have hbr := (hPart.bracket (i + 1) hi1 hr1).1
    have hle : CReal.ofRat q ≤ CReal.ofRat (ivals[i + 1]'hi1).1 := (CReal.ofRat_le_iff _ _).mpr hqHi
    grind
  exact validRange_interval_iff polys prog hB hab hNoZero q hqa hqb

/-- **Rightmost unbounded cell soundness `(roots[last], +∞)`**: any rational sample
`q ≥ (ivals[last]).2` decides `ValidAt prog p` for every `p > roots[last]`. -/
public theorem validRange_cell_iff_right
    (polys : List FmpzPoly) (prog : CReal → GExpr GTy.denote .set)
    (hB : BarrierOk polys prog)
    {ivals : List (Rat × Rat)} {roots : List CReal}
    (hPart : RealRootPartition (polyProdList polys) ivals roots)
    (hpos : 0 < ivals.length)
    (q : Rat) (hq : (ivals[ivals.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).2 ≤ q) :
    ∀ p : CReal,
      roots[roots.length - 1]'(Nat.sub_lt (hPart.len_eq ▸ hpos) Nat.zero_lt_one) < p →
      (ValidAt prog p ↔ ValidAt prog (CReal.ofRat q)) := by
  let last := ivals.length - 1
  have hlast_i : last < ivals.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hlast_r : last < roots.length := hPart.len_eq ▸ hlast_i
  have hlen_eq : roots.length - 1 = last := by dsimp only [last]; rw [hPart.len_eq]
  have hNoZero : ∀ x : CReal, roots[last]'hlast_r < x → ¬ PolyZeros polys x := by
    intro x hgt hzero
    have hprod := (evalZPolyReal_polyProdList_eq_zero_iff polys x).mpr hzero
    obtain ⟨k, hk, hkx⟩ := hPart.complete x hprod
    by_cases hkl : k = last
    · subst hkl; rw [hkx] at hgt; exact hgt.2 rfl
    · have hklt : k < last := by
        have : k < roots.length := hk
        have : last = roots.length - 1 := hlen_eq.symm
        omega
      have hlt_r := realRootPartition_strict_asc hPart hk hlast_r hklt
      rw [hkx] at hlt_r; grind
  have hqR : roots[last]'hlast_r < CReal.ofRat q := by
    have hbr := (hPart.bracket last hlast_i hlast_r).2
    have hle : CReal.ofRat (ivals[last]'hlast_i).2 ≤ CReal.ofRat q :=
      (CReal.ofRat_le_iff _ _).mpr hq
    grind
  intro p hp
  have hp' : roots[last]'hlast_r < p := by
    simpa [hlen_eq] using hp
  exact validAt_iff_of_no_zero_between hB
    (fun _ x hpx _ => hNoZero x (by grind))
    (fun _ x hqx _ => hNoZero x (by grind))

/-! ## 6. `TouchSet` / `SetDisjoint3` Disjointness Bridge & `tightClearanceDemo` -/

/-- Helper: boundary disjointness makes the subspace interior of `∂A ∩ ∂B` empty in any `U`. -/
private theorem not_interiorIn_touch_of_boundary_disjoint
    {U A B : Set3} (hDisj : SetDisjoint3 (Boundary A) (Boundary B)) (p : Pt3) :
    ¬ InteriorIn U (fun q => Boundary A q ∧ Boundary B q) p := by
  rintro ⟨hUp, r, hr, hsub⟩
  obtain ⟨hA, hB⟩ := hsub p (cReal_ball_self hr) hUp
  exact hDisj p hA hB

/-- **Boundary Disjointness → Empty `TouchSet`**: if `SetDisjoint3 (Boundary A) (Boundary B)`
(e.g. from `GroebnerSet3Bridge` L3 Nullstellensatz or `BoxSet3Real` separation), then
`TouchSet U A B` is everywhere empty in every carrier `U`. -/
public theorem touchSet_empty_of_boundary_disjoint
    {U A B : Set3} (hDisj : SetDisjoint3 (Boundary A) (Boundary B)) :
    SetEq3 (TouchSet U A B) (fun _ => False) := by
  intro p
  constructor
  · rintro ⟨_, hcl⟩
    obtain ⟨q, _, _, hInt⟩ := hcl (1 : CReal) CReal.zero_lt_one
    exact not_interiorIn_touch_of_boundary_disjoint hDisj q hInt
  · exact False.elim

/-- **Boundary Disjointness → `¬ TouchLineOf`**: disjoint boundaries admit no contact line. -/
public theorem not_touchLineOf_of_boundary_disjoint
    {A B : Set3} (hDisj : SetDisjoint3 (Boundary A) (Boundary B)) (seg : Pt3 × Pt3) :
    ¬ TouchLineOf A B seg := by
  rintro ⟨_, _, p, hInt⟩
  exact not_interiorIn_touch_of_boundary_disjoint hDisj p hInt

/-- **Boundary Disjointness → `¬ TouchFaceOf`**: disjoint boundaries admit no contact face. -/
public theorem not_touchFaceOf_of_boundary_disjoint
    {A B : Set3} (hDisj : SetDisjoint3 (Boundary A) (Boundary B)) (F : Set3) :
    ¬ TouchFaceOf A B F := by
  rintro ⟨_, _, _, _, _, _, p, hInt⟩
  exact not_interiorIn_touch_of_boundary_disjoint hDisj p hInt

/-- Closed disjoint sets have disjoint boundaries. -/
public theorem boundary_disjoint_of_closed_disjoint
    {A B : Set3} (hA : IsClosed3 A) (hB : IsClosed3 B) (hDisj : SetDisjoint3 A B) :
    SetDisjoint3 (Boundary A) (Boundary B) :=
  fun p hAp hBp => hDisj p (hA p hAp.1) (hB p hBp.1)

/-- Helper: strict square bound `x * x < r * r` (`r > 0`) implies `-r < x ∧ x < r`. -/
private theorem sq_lt_sq_bounds_loc {x r : CReal} (hr : (0 : CReal) < r) (h : x * x < r * r) :
    -r < x ∧ x < r := by
  constructor
  · apply Classical.byContradiction; intro hle
    have hge : r ≤ -x := by grind
    have h1 := CReal.mul_le_mul_of_nonneg_left hge hr.1
    have h2 := CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr.1 hge)
    have hsq : r * r ≤ (-x) * (-x) := CReal.le_trans h1 h2
    grind
  · apply Classical.byContradiction; intro hle
    have hge : r ≤ x := by grind
    have h1 := CReal.mul_le_mul_of_nonneg_left hge hr.1
    have h2 := CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr.1 hge)
    have hsq : r * r ≤ x * x := CReal.le_trans h1 h2
    grind

/-- Helper: open-ball coordinate difference bounds. -/
private theorem ball_coord_diff_bounds {p q : Pt3} {r : CReal}
    (hr : (0 : CReal) < r) (hq : Ball p r q) :
    (-r < p.1 - q.1 ∧ p.1 - q.1 < r) ∧
    (-r < p.2.1 - q.2.1 ∧ p.2.1 - q.2.1 < r) ∧
    (-r < p.2.2 - q.2.2 ∧ p.2.2 - q.2.2 < r) := by
  unfold Ball distSq at hq
  have hx := CReal.sq_nonneg (p.1 - q.1)
  have hy := CReal.sq_nonneg (p.2.1 - q.2.1)
  have hz := CReal.sq_nonneg (p.2.2 - q.2.2)
  exact ⟨sq_lt_sq_bounds_loc hr (by grind),
         sq_lt_sq_bounds_loc hr (by grind),
         sq_lt_sq_bounds_loc hr (by grind)⟩

/-- Every closed axis-aligned `BoxSet3Real` is topologically closed (`IsClosed3`). -/
public theorem isClosed3_boxSet3Real (x0 y0 z0 x1 y1 z1 : CReal) :
    IsClosed3 (BoxSet3Real x0 y0 z0 x1 y1 z1) := by
  intro p hcl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Classical.byContradiction; intro hlt
    have hr : (0 : CReal) < x0 - p.1 := by grind
    obtain ⟨q, hqball, hqbox⟩ := hcl (x0 - p.1) hr
    have hxb := (ball_coord_diff_bounds hr hqball).1
    have := hqbox.1; grind
  · apply Classical.byContradiction; intro hgt
    have hr : (0 : CReal) < p.1 - x1 := by grind
    obtain ⟨q, hqball, hqbox⟩ := hcl (p.1 - x1) hr
    have hxb := (ball_coord_diff_bounds hr hqball).1
    have := hqbox.2.1; grind
  · apply Classical.byContradiction; intro hlt
    have hr : (0 : CReal) < y0 - p.2.1 := by grind
    obtain ⟨q, hqball, hqbox⟩ := hcl (y0 - p.2.1) hr
    have hyb := (ball_coord_diff_bounds hr hqball).2.1
    have := hqbox.2.2.1; grind
  · apply Classical.byContradiction; intro hgt
    have hr : (0 : CReal) < p.2.1 - y1 := by grind
    obtain ⟨q, hqball, hqbox⟩ := hcl (p.2.1 - y1) hr
    have hyb := (ball_coord_diff_bounds hr hqball).2.1
    have := hqbox.2.2.2.1; grind
  · apply Classical.byContradiction; intro hlt
    have hr : (0 : CReal) < z0 - p.2.2 := by grind
    obtain ⟨q, hqball, hqbox⟩ := hcl (z0 - p.2.2) hr
    have hzb := (ball_coord_diff_bounds hr hqball).2.2
    have := hqbox.2.2.2.2.1; grind
  · apply Classical.byContradiction; intro hgt
    have hr : (0 : CReal) < p.2.2 - z1 := by grind
    obtain ⟨q, hqball, hqbox⟩ := hcl (p.2.2 - z1) hr
    have hzb := (ball_coord_diff_bounds hr hqball).2.2
    have := hqbox.2.2.2.2.2; grind

/-- Left block `[0, 10]³` of `tightClearanceDemo`. -/
public abbrev tightClearanceBoxA : Set3 :=
  BoxSet3Real 0 0 0 (CReal.ofRat 10) (CReal.ofRat 10) (CReal.ofRat 10)

/-- Right block `[10 + 10⁻⁸, 20 + 10⁻⁸] × [0, 10]²` of `tightClearanceDemo`. -/
public abbrev tightClearanceBoxB : Set3 :=
  BoxSet3Real
    (CReal.ofRat ((10 : Rat) + tightClearanceEps)) 0 0
    (CReal.ofRat ((20 : Rat) + tightClearanceEps)) (CReal.ofRat 10) (CReal.ofRat 10)

/-- Exact `10⁻⁸` mm disjointness of the two blocks in `tightClearanceDemo`. -/
public theorem tightClearance_boxes_disjoint :
    SetDisjoint3 tightClearanceBoxA tightClearanceBoxB := by
  intro p hA hB
  have hle : CReal.ofRat ((10 : Rat) + tightClearanceEps) ≤ CReal.ofRat 10 :=
    CReal.le_trans hB.1 hA.2.1
  have hrat : (10 : Rat) + tightClearanceEps ≤ (10 : Rat) :=
    (CReal.ofRat_le_iff _ _).mp hle
  have heps : (0 : Rat) < tightClearanceEps := by
    unfold tightClearanceEps
    rw [Rat.div_def]
    exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (by decide))
  grind

/-- Boundary disjointness of the two blocks in `tightClearanceDemo`. -/
public theorem tightClearance_boxes_boundary_disjoint :
    SetDisjoint3 (Boundary tightClearanceBoxA) (Boundary tightClearanceBoxB) :=
  boundary_disjoint_of_closed_disjoint
    (isClosed3_boxSet3Real _ _ _ _ _ _)
    (isClosed3_boxSet3Real _ _ _ _ _ _)
    tightClearance_boxes_disjoint

/-- `tightClearanceDemo` blocks have no coplanar contact face (`¬ TouchFaceOf`). -/
public theorem tightClearance_no_touchFace :
    ∀ F : Set3, ¬ TouchFaceOf tightClearanceBoxA tightClearanceBoxB F :=
  not_touchFaceOf_of_boundary_disjoint tightClearance_boxes_boundary_disjoint

/-- `tightClearanceDemo` blocks have no 1D contact line (`¬ TouchLineOf`). -/
public theorem tightClearance_no_touchLine :
    ∀ seg : Pt3 × Pt3, ¬ TouchLineOf tightClearanceBoxA tightClearanceBoxB seg :=
  not_touchLineOf_of_boundary_disjoint tightClearance_boxes_boundary_disjoint

/-- `TouchSet` of the two `tightClearanceDemo` blocks is everywhere empty in any carrier `U`. -/
public theorem tightClearance_touchSet_empty (U : Set3) :
    SetEq3 (TouchSet U tightClearanceBoxA tightClearanceBoxB) (fun _ => False) :=
  touchSet_empty_of_boundary_disjoint tightClearance_boxes_boundary_disjoint

/-- `tightClearanceDemo` succeeds and evaluates to the regularized union of the two disjoint
`10⁻⁸`-separated blocks with non-empty 3D interior. -/
public theorem tightClearance_demo_wp_valid :
    wp (tightClearanceDemo GTy.denote)
      (fun S => SetEq3 S (RegUnion tightClearanceBoxA tightClearanceBoxB) ∧
                ∃ x : Pt3, Interior S x) := by
  have heps : (0 : Rat) < tightClearanceEps := by
    unfold tightClearanceEps
    rw [Rat.div_def]
    exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (by decide))
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial,
    by dsimp only [RealExpr.eval]; grind,
    by dsimp only [RealExpr.eval]; grind,
    by dsimp only [RealExpr.eval]; grind,
    trivial, trivial, trivial, trivial, trivial, trivial,
    (CReal.ofRat_lt_iff _ _).mpr (by grind),
    by dsimp only [RealExpr.eval]; grind,
    by dsimp only [RealExpr.eval]; grind,
    setEq3_refl _, (CReal.ofRat 5, CReal.ofRat 5, CReal.ofRat 5), ?_⟩
  refine ⟨(1 : CReal), CReal.zero_lt_one, fun q hq => ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := cReal_ball_sub_ball CReal.zero_lt_one hq
  intro r hr
  refine ⟨q, cReal_ball_self hr, δ, hδ, fun w hw => Or.inl ?_⟩
  rcases ball_coord_diff_bounds CReal.zero_lt_one (hsub w hw) with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  dsimp only [tightClearanceBoxA, BoxSet3Real, RealExpr.eval]
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-! ## 7. Bracket `#validRange` End-to-End Instantiation -/

/-- Helper: exact evaluation of the two bracket barrier factors `[0, 1]` and `[-20, 1]`. -/
private theorem bracket_barrier_eval_x (x : CReal) :
    Query.Ref.evalZPolyReal [0, 1] x = x ∧
    Query.Ref.evalZPolyReal [-20, 1] x = x - CReal.ofRat 20 := by
  constructor
  · simp only [Query.Ref.evalZPolyReal]
    have h0 : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
    have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
    rw [h0, h1]; grind
  · simp only [Query.Ref.evalZPolyReal]
    have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
    have hm20 : CReal.ofRat ((-20 : Int) : Rat) = -CReal.ofRat 20 := by
      rw [Rat.intCast_neg, CReal.ofRat_neg]; rfl
    rw [h1, hm20]; grind

/-- Unconditional `BarrierOk` for `bracketValidRange` derived directly via
`barrierOk_of_sign_invariant` (IVT sign-constancy bridge). -/
public theorem bracket_barrier_ok_via_ivt :
    BarrierOk bracketValidRange.barriers (bracketParamProg GTy.denote) := by
  apply barrierOk_of_sign_invariant bracketValidRange.barriers (bracketParamProg GTy.denote)
  intro a b hSigns
  have hs0 := (hSigns [0, 1] (by simp [bracketValidRange])).2.2.1
  have hs20 := (hSigns [-20, 1] (by simp [bracketValidRange])).2.2.2
  rw [(bracket_barrier_eval_x a).1, (bracket_barrier_eval_x b).1] at hs0
  rw [(bracket_barrier_eval_x a).2, (bracket_barrier_eval_x b).2] at hs20
  rw [bracket_valid_domain_open_0_20 a, bracket_valid_domain_open_0_20 b]
  have h20 : a < CReal.ofRat 20 ↔ b < CReal.ofRat 20 := by
    constructor <;> intro h <;> grind
  exact ⟨fun ⟨h1, h2⟩ => ⟨hs0.mp h1, h20.mp h2⟩,
         fun ⟨h1, h2⟩ => ⟨hs0.mpr h1, h20.mpr h2⟩⟩

/-- Certified `RealRootPartition` for `bracketValidRange.barriers = [[0, 1], [-20, 1]]`
with isolating intervals `[(-1, 1), (19, 21)]` and exact roots `[0, 20]`. -/
public theorem bracket_realRootPartition :
    RealRootPartition
      (polyProdList bracketValidRange.barriers)
      [((-1 : Rat), (1 : Rat)), ((19 : Rat), (21 : Rat))]
      [(0 : CReal), CReal.ofRat 20] := by
  have hzero_iff : ∀ x : CReal,
      Query.Ref.evalZPolyReal (polyProdList bracketValidRange.barriers) x = (0 : CReal) ↔
        x = (0 : CReal) ∨ x = CReal.ofRat 20 := by
    intro x
    rw [evalZPolyReal_polyProdList_eq_zero_iff]
    constructor
    · rintro ⟨f, hf, hfx⟩
      simp only [bracketValidRange, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · left; rw [(bracket_barrier_eval_x x).1] at hfx; exact hfx
      · right; rw [(bracket_barrier_eval_x x).2] at hfx; grind
    · rintro (rfl | rfl)
      · exact ⟨[0, 1], by simp [bracketValidRange], (bracket_barrier_eval_x 0).1⟩
      · refine ⟨[-20, 1], by simp [bracketValidRange], ?_⟩
        rw [(bracket_barrier_eval_x (CReal.ofRat 20)).2]; grind
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => exact (hzero_iff (0 : CReal)).mpr (Or.inl rfl)
    | 1 => exact (hzero_iff (CReal.ofRat 20)).mpr (Or.inr rfl)
    | k + 2 => simp at hi; omega
  · intro i hi hr
    match i with
    | 0 =>
      exact ⟨(CReal.ofRat_lt_iff (-1) 0).mpr (by decide),
             (CReal.ofRat_lt_iff 0 1).mpr (by decide)⟩
    | 1 =>
      exact ⟨(CReal.ofRat_lt_iff 19 20).mpr (by decide),
             (CReal.ofRat_lt_iff 20 21).mpr (by decide)⟩
    | k + 2 => simp at hi; omega
  · intro i j hi hj hij
    match i, j with
    | 0, 1 => simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 0, 0 => omega
    | 1, 0 => omega
    | 1, 1 => omega
    | k + 2, _ => simp at hi; omega
    | _, k + 2 => simp at hj; omega
  · intro x hx
    rcases (hzero_iff x).mp hx with rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩

/-- **End-to-End Bracket `#validRange` Complete 3-Cell Certification**:
directly certifies `(-∞, 0)` (invalid via sample `-1`), `(0, 20)` (valid via sample `10`),
and `(20, +∞)` (invalid via sample `21`) via `bracket_realRootPartition` and
`validRange_cell_iff_{left,mid,right}`. -/
public theorem bracket_validRange_cells_complete :
    (∀ p : CReal, p < (0 : CReal) → ¬ ValidAt (bracketParamProg GTy.denote) p) ∧
    (∀ p : CReal, (0 : CReal) < p → p < CReal.ofRat 20 →
      ValidAt (bracketParamProg GTy.denote) p) ∧
    (∀ p : CReal, CReal.ofRat 20 < p → ¬ ValidAt (bracketParamProg GTy.denote) p) := by
  have hB := bracket_barrier_ok_via_ivt
  have hPart := bracket_realRootPartition
  have hSampleLeft : ¬ ValidAt (bracketParamProg GTy.denote) (CReal.ofRat (-1)) := by
    rw [bracket_valid_domain_open_0_20]
    rintro ⟨h0, _⟩
    exact absurd ((CReal.ofRat_lt_iff 0 (-1)).mp h0) (by decide)
  have hSampleMid : ValidAt (bracketParamProg GTy.denote) (CReal.ofRat 10) :=
    bracket_valid_at_10
  have hSampleRight : ¬ ValidAt (bracketParamProg GTy.denote) (CReal.ofRat 21) := by
    rw [bracket_valid_domain_open_0_20]
    rintro ⟨_, h20⟩
    exact absurd ((CReal.ofRat_lt_iff 21 20).mp h20) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hiff := validRange_cell_iff_left bracketValidRange.barriers
      (bracketParamProg GTy.denote) hB hPart (by decide) (-1 : Rat) (by decide) p hp
    exact fun hvp => hSampleLeft (hiff.mp hvp)
  · intro p hp0 hp20
    have hiff := validRange_cell_iff_mid bracketValidRange.barriers
      (bracketParamProg GTy.denote) hB hPart (i := 0) (by decide) (by decide)
      (10 : Rat) (by decide) (by decide) p hp0 hp20
    exact hiff.mpr hSampleMid
  · intro p hp20
    have hiff := validRange_cell_iff_right bracketValidRange.barriers
      (bracketParamProg GTy.denote) hB hPart (by decide) (21 : Rat) (by decide) p hp20
    exact fun hvp => hSampleRight (hiff.mp hvp)

/-! ## 8. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 queryEvalZPolyReal_eq_flint
#assert_std3 queryEvalZPolyReal_ofRat
#assert_std3 queryEvalZPolyReal_normalise
#assert_std3 queryEvalZPolyReal_neg
#assert_std3 queryEvalZPolyReal_mul
#assert_std3 evalZPolyReal_polyProdList_eq_zero_iff
#assert_std3 cReal_exists_rat_between
#assert_std3 evalZPolyReal_ivt
#assert_std3 evalZPolyReal_ivt_rev
#assert_std3 evalZPolyReal_same_sign_of_no_zero
#assert_std3 evalZPolyReal_same_neg_of_no_zero
#assert_std3 barrierOk_of_sign_invariant
#assert_std3 barrierOk_of_poly_pos_conj
#assert_std3 realRootPartition_strict_asc
#assert_std3 realRootPartition_midpoint_in_cell
#assert_std3 validRange_cell_iff_empty
#assert_std3 validRange_cell_iff_left
#assert_std3 validRange_cell_iff_mid
#assert_std3 validRange_cell_iff_right
#assert_std3 touchSet_empty_of_boundary_disjoint
#assert_std3 not_touchLineOf_of_boundary_disjoint
#assert_std3 not_touchFaceOf_of_boundary_disjoint
#assert_std3 boundary_disjoint_of_closed_disjoint
#assert_std3 isClosed3_boxSet3Real
#assert_std3 tightClearance_boxes_disjoint
#assert_std3 tightClearance_boxes_boundary_disjoint
#assert_std3 tightClearance_no_touchFace
#assert_std3 tightClearance_no_touchLine
#assert_std3 tightClearance_touchSet_empty
#assert_std3 tightClearance_demo_wp_valid
#assert_std3 bracket_barrier_ok_via_ivt
#assert_std3 bracket_realRootPartition
#assert_std3 bracket_validRange_cells_complete

end LeanQbe.T.Examples.BRep.Query.Proofs
