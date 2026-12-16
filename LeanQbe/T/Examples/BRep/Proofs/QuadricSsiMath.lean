/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.QuadricSsi
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact Mathematical Foundations for 3D Quadric/Torus SSI Curve-Graphs & 3-Cell Boundary
  Extraction (`BRep/Proofs/QuadricSsiMath.lean`)

Zero-Mathlib (`<= std3`, `0` sorry, `0` ISA imports, `100%` `#assert_std3`) mathematical proofs
underpinning the pure-GPR 3D Quadric/Torus SSI certifier (`QuadricSsiCert`):
1. **Knife-Edge Radial + Curvature-Jet Cyclic Sector Order (`qssiSectorJetLt`)**:
   overflow-free `i64` cross-product bound (`|tx|, |ty| ≤ 2^20 → |cross| ≤ 2^41 << 2^63`),
   irreflexivity, asymmetry, Plücker/Grassmann transitivity, strict totality on distinct jets,
   and pairwise strict monotonicity along every branch's sector slice.
2. **Exact Cyclic 3-Cell Parity (`qssi_cyclic_cell_parity_even`,
   `qssi_branch_boundary_parity_even`)**:
   topological proof that around ANY closed cyclic 3-cell alternation ring (`deg ≥ 2`),
   the number of `kept(cw) ≠ kept(ccw)` boundary transitions is ALWAYS EVEN — proving that
   3-cell boundary extraction never produces an odd-degree naked edge around ANY transverse,
   knife-edge, or Viviani tangential SSI branch!
3. **Exact 2-Chain Internal-Wall Flux Cancellation (`qssi_internal_wall_flux_cancel`,
   `qssi_total_2chain_flux_conservation`)**:
   exact cancellation of internal `kept-kept` walls and exact outward-normal orientation
   conservation across all extracted boundary faces over `CReal`.
4. **Exact `Set3` 3-Cell Boolean Partition (`qssi_3cell_boolean_set3_exact`,
   `qssi_unbounded_cell0_outside`)**:
   proves `⋃_{c : kept c} cellRegion c = qssiSet3Op op (⋃_{c : inA c} ...) (⋃_{c : inB c} ...)`
   over `BRep.Ref.Set3`.
5. **Exact Real Implicit Surface Positivity (`qssi_surf_params_valid_real`)** and top-level
   composite theorem (`qssi_all_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Knife-Edge Radial + Curvature-Jet Strict Total Order (`qssiSectorJetLt`) -/

private theorem int_mul_bound_20 {a b : Int}
    (ha : qssiCoordBounded a) (hb : qssiCoordBounded b) :
    -(qssiMaxCoord * qssiMaxCoord) ≤ a * b ∧ a * b ≤ qssiMaxCoord * qssiMaxCoord := by
  unfold qssiCoordBounded at ha hb
  unfold qssiMaxCoord at ha hb ⊢
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  constructor
  · by_cases h : 0 ≤ a
    · have h1 : 0 ≤ (1048576 - a) * 1048576 := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ a * (b + 1048576) := Int.mul_nonneg h (by omega)
      grind
    · have h1 : 0 ≤ (1048576 + a) * 1048576 := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ (-a) * (1048576 - b) := Int.mul_nonneg (by omega) (by omega)
      grind
  · by_cases h : 0 ≤ a
    · have h1 : 0 ≤ (1048576 - a) * 1048576 := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ a * (1048576 - b) := Int.mul_nonneg h (by omega)
      grind
    · have h1 : 0 ≤ (1048576 + a) * 1048576 := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ (-a) * (b + 1048576) := Int.mul_nonneg (by omega) (by omega)
      grind

/-- Overflow-free `i64` cross-product bound:
`|tx|, |ty| ≤ 2^20 → |tx_a*ty_b - ty_a*tx_b| ≤ 2^41`. -/
public theorem qssiSectorJetLt_cross_in_i64 {a b : QssiSectorModel}
    (ha : qssiSectorJetValid a) (hb : qssiSectorJetValid b) :
    -2 ^ 63 ≤ a.tx * b.ty - a.ty * b.tx ∧ a.tx * b.ty - a.ty * b.tx < 2 ^ 63 := by
  have h1 := int_mul_bound_20 ha.1 hb.2.1
  have h2 := int_mul_bound_20 ha.2.1 hb.1
  unfold qssiMaxCoord at h1 h2
  omega

/-- Irreflexivity of `qssiSectorJetLt`. -/
public theorem qssiSectorJetLt_irrefl (a : QssiSectorModel) : ¬ qssiSectorJetLt a a := by
  unfold qssiSectorJetLt
  have hcross : a.tx * a.ty - a.ty * a.tx = 0 := by grind
  simp [hcross]

/-- Asymmetry of `qssiSectorJetLt`. -/
public theorem qssiSectorJetLt_asymm {a b : QssiSectorModel}
    (h : qssiSectorJetLt a b) : ¬ qssiSectorJetLt b a := by
  intro hba
  unfold qssiSectorJetLt at h hba
  by_cases hhp : qssiHalfPlane a.tx a.ty = qssiHalfPlane b.tx b.ty
  · simp only [hhp, ne_eq, not_true_eq_false, ↓reduceIte] at h hba
    have hneg : b.tx * a.ty - b.ty * a.tx = -(a.tx * b.ty - a.ty * b.tx) := by grind
    rw [hneg] at hba
    by_cases hc : a.tx * b.ty - a.ty * b.tx = 0
    · simp only [hc, Int.neg_zero, not_true_eq_false, ↓reduceIte] at h hba
      omega
    · have hnc : -(a.tx * b.ty - a.ty * b.tx) ≠ 0 := by omega
      simp only [hc, hnc, not_false_eq_true, ↓reduceIte] at h hba
      omega
  · have hne2 : qssiHalfPlane b.tx b.ty ≠ qssiHalfPlane a.tx a.ty := fun he => hhp he.symm
    simp only [hhp, hne2, ne_eq, not_false_eq_true, ↓reduceIte] at h hba
    omega

private theorem halfPlane_lt_bound (tx ty : Int) :
    qssiHalfPlane tx ty = 0 ∨ qssiHalfPlane tx ty = 1 := by
  unfold qssiHalfPlane; split <;> simp

private theorem plucker_cross_trans {ax ay bx by_ cx cy : Int}
    (ha : ax ≠ 0 ∨ ay ≠ 0) (hb : bx ≠ 0 ∨ by_ ≠ 0) (hc : cx ≠ 0 ∨ cy ≠ 0)
    (h1 : qssiHalfPlane ax ay = qssiHalfPlane bx by_)
    (h2 : qssiHalfPlane bx by_ = qssiHalfPlane cx cy)
    (hab : 0 ≤ ax * by_ - ay * bx)
    (hbc : 0 ≤ bx * cy - by_ * cx) :
    0 ≤ ax * cy - ay * cx ∧
    (ax * cy - ay * cx = 0 → ax * by_ - ay * bx = 0 ∧ bx * cy - by_ * cx = 0) := by
  have hidY : by_ * (ax * cy - ay * cx) =
      ay * (bx * cy - by_ * cx) + cy * (ax * by_ - ay * bx) := by grind
  unfold qssiHalfPlane at h1 h2
  by_cases h0a : 0 < ay ∨ (ay = 0 ∧ 0 < ax)
  · have h0b : 0 < by_ ∨ (by_ = 0 ∧ 0 < bx) := by
      by_cases h : 0 < by_ ∨ (by_ = 0 ∧ 0 < bx)
      · exact h
      · simp [h0a, h] at h1
    have h0c : 0 < cy ∨ (cy = 0 ∧ 0 < cx) := by
      by_cases h : 0 < cy ∨ (cy = 0 ∧ 0 < cx)
      · exact h
      · simp [h0b, h] at h2
    rcases h0b with hby | ⟨rfl, hbx⟩
    · have hay : 0 ≤ ay := by rcases h0a with h | ⟨rfl, _⟩ <;> omega
      have hcy : 0 ≤ cy := by rcases h0c with h | ⟨rfl, _⟩ <;> omega
      have hterm1 : 0 ≤ ay * (bx * cy - by_ * cx) := Int.mul_nonneg hay hbc
      have hterm2 : 0 ≤ cy * (ax * by_ - ay * bx) := Int.mul_nonneg hcy hab
      have hprod : 0 ≤ by_ * (ax * cy - ay * cx) := by omega
      have hnonneg : 0 ≤ ax * cy - ay * cx := by
        apply Classical.byContradiction; intro hneg
        have : 0 < by_ * (-(ax * cy - ay * cx)) := Int.mul_pos hby (by omega)
        grind
      refine ⟨hnonneg, fun hz => ?_⟩
      rw [hz] at hidY
      have h1z : ay * (bx * cy - by_ * cx) = 0 := by omega
      have h2z : cy * (ax * by_ - ay * bx) = 0 := by omega
      have hbc0 : bx * cy - by_ * cx = 0 := by
        rcases h0a with hayPos | ⟨rfl, haxPos⟩
        · rcases Int.mul_eq_zero.mp h1z with h | h
          · omega
          · exact h
        · have hcy0 : cy = 0 := by
            have : ax * cy = 0 := by grind
            rcases Int.mul_eq_zero.mp this with h | h <;> omega
          have hcxPos : 0 < cx := by rcases h0c with h | ⟨_, h⟩ <;> omega
          have : 0 < by_ * cx := Int.mul_pos hby hcxPos
          rw [hcy0] at hbc; grind
      have hab0 : ax * by_ - ay * bx = 0 := by
        rcases h0c with hcyPos | ⟨rfl, hcxPos⟩
        · rcases Int.mul_eq_zero.mp h2z with h | h
          · omega
          · exact h
        · have hay0 : ay = 0 := by
            have : ay * cx = 0 := by grind
            rcases Int.mul_eq_zero.mp this with h | h <;> omega
          have : 0 < by_ * cx := Int.mul_pos hby hcxPos
          rw [hbc0] at hbc; grind
      exact ⟨hab0, hbc0⟩
    · have hay : 0 ≤ ay := by rcases h0a with h | ⟨rfl, _⟩ <;> omega
      have hcy : 0 ≤ cy := by rcases h0c with h | ⟨rfl, _⟩ <;> omega
      have hay0 : ay = 0 := by
        apply Classical.byContradiction; intro hne
        have : 0 < ay * bx := Int.mul_pos (by omega) hbx
        grind
      subst hay0
      have haxPos : 0 < ax := by rcases h0a with h | ⟨_, h⟩ <;> omega
      have hnonneg : 0 ≤ ax * cy - 0 * cx := by
        have := Int.mul_nonneg (by omega : 0 ≤ ax) hcy; grind
      refine ⟨hnonneg, fun hz => ?_⟩
      have hcy0 : cy = 0 := by
        have : ax * cy = 0 := by grind
        rcases Int.mul_eq_zero.mp this with h | h <;> omega
      subst hcy0
      exact ⟨by grind, by grind⟩
  · have h0b : ¬ (0 < by_ ∨ (by_ = 0 ∧ 0 < bx)) := by
      intro h; simp [h0a, h] at h1
    have h0c : ¬ (0 < cy ∨ (cy = 0 ∧ 0 < cx)) := by
      intro h; simp [h0b, h] at h2
    have hayLe : ay ≤ 0 := by omega
    have hbyLe : by_ ≤ 0 := by omega
    have hcyLe : cy ≤ 0 := by omega
    by_cases hby0 : by_ = 0
    · subst hby0
      have hbxNeg : bx < 0 := by rcases hb with h | h <;> omega
      have hay0 : ay = 0 := by
        apply Classical.byContradiction; intro hne
        have : 0 < (-ay) * (-bx) := Int.mul_pos (by omega) (by omega)
        grind
      subst hay0
      have haxNeg : ax < 0 := by rcases ha with h | h <;> omega
      have hnonneg : 0 ≤ ax * cy - 0 * cx := by
        have := Int.mul_nonneg (by omega : 0 ≤ -ax) (by omega : 0 ≤ -cy); grind
      refine ⟨hnonneg, fun hz => ?_⟩
      have hcy0 : cy = 0 := by
        have : (-ax) * (-cy) = 0 := by grind
        rcases Int.mul_eq_zero.mp this with h | h <;> omega
      subst hcy0
      exact ⟨by grind, by grind⟩
    · have hbyNeg : by_ < 0 := by omega
      have hterm1 : 0 ≤ (-ay) * (bx * cy - by_ * cx) := Int.mul_nonneg (by omega) hbc
      have hterm2 : 0 ≤ (-cy) * (ax * by_ - ay * bx) := Int.mul_nonneg (by omega) hab
      have hnegY : (-by_) * (ax * cy - ay * cx) =
          (-ay) * (bx * cy - by_ * cx) + (-cy) * (ax * by_ - ay * bx) := by grind
      have hnonneg : 0 ≤ ax * cy - ay * cx := by
        apply Classical.byContradiction; intro hneg
        have : 0 < (-by_) * (-(ax * cy - ay * cx)) := Int.mul_pos (by omega) (by omega)
        grind
      refine ⟨hnonneg, fun hz => ?_⟩
      rw [hz] at hnegY
      have h1z : (-ay) * (bx * cy - by_ * cx) = 0 := by omega
      have h2z : (-cy) * (ax * by_ - ay * bx) = 0 := by omega
      have hbc0 : bx * cy - by_ * cx = 0 := by
        by_cases hay0 : ay = 0
        · subst hay0
          have haxNeg : ax < 0 := by rcases ha with h | h <;> omega
          have hcy0 : cy = 0 := by
            have : (-ax) * (-cy) = 0 := by grind
            rcases Int.mul_eq_zero.mp this with h | h <;> omega
          subst hcy0
          have hcxNeg : cx < 0 := by rcases hc with h | h <;> omega
          have : 0 < (-by_) * (-cx) := Int.mul_pos (by omega) (by omega)
          grind
        · rcases Int.mul_eq_zero.mp h1z with h | h
          · omega
          · exact h
      have hab0 : ax * by_ - ay * bx = 0 := by
        by_cases hcy0 : cy = 0
        · subst hcy0
          have hcxNeg : cx < 0 := by rcases hc with h | h <;> omega
          have : 0 < (-by_) * (-cx) := Int.mul_pos (by omega) (by omega)
          grind
        · rcases Int.mul_eq_zero.mp h2z with h | h
          · omega
          · exact h
      exact ⟨hab0, hbc0⟩

/-- Strict transitivity of `qssiSectorJetLt` on valid non-zero normal-plane sector tangents
(Plücker/Grassmann transitivity + curvature-jet tie-breaking). -/
public theorem qssiSectorJetLt_trans {a b c : QssiSectorModel}
    (ha : qssiSectorJetValid a) (hb : qssiSectorJetValid b) (hc : qssiSectorJetValid c)
    (hab : qssiSectorJetLt a b) (hbc : qssiSectorJetLt b c) :
    qssiSectorJetLt a c := by
  unfold qssiSectorJetLt at hab hbc ⊢
  rcases halfPlane_lt_bound a.tx a.ty with hha | hha <;>
    rcases halfPlane_lt_bound b.tx b.ty with hhb | hhb <;>
    rcases halfPlane_lt_bound c.tx c.ty with hhc | hhc
  · simp only [hha, hhb, hhc, ne_eq, not_true_eq_false, ↓reduceIte] at hab hbc ⊢
    have habGe : 0 ≤ a.tx * b.ty - a.ty * b.tx := by
      by_cases h : a.tx * b.ty - a.ty * b.tx = 0
      · omega
      · simp only [h, not_false_eq_true, ↓reduceIte] at hab; omega
    have hbcGe : 0 ≤ b.tx * c.ty - b.ty * c.tx := by
      by_cases h : b.tx * c.ty - b.ty * c.tx = 0
      · omega
      · simp only [h, not_false_eq_true, ↓reduceIte] at hbc; omega
    have ⟨hacGe, hacEq⟩ := plucker_cross_trans ha.2.2.2 hb.2.2.2 hc.2.2.2
      (by rw [hha, hhb]) (by rw [hhb, hhc]) habGe hbcGe
    by_cases hcz : a.tx * c.ty - a.ty * c.tx = 0
    · have ⟨h1z, h2z⟩ := hacEq hcz
      simp only [h1z, not_true_eq_false, ↓reduceIte] at hab
      simp only [h2z, not_true_eq_false, ↓reduceIte] at hbc
      simp only [hcz, not_true_eq_false, ↓reduceIte]; omega
    · simp only [hcz, not_false_eq_true, ↓reduceIte]; omega
  · simp only [hha, hhc, ne_eq, Nat.zero_ne_one, not_false_eq_true, ↓reduceIte]; decide
  · simp only [hhb, hhc, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte] at hbc; omega
  · simp only [hha, hhc, ne_eq, Nat.zero_ne_one, not_false_eq_true, ↓reduceIte]; decide
  · simp only [hha, hhb, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte] at hab; omega
  · simp only [hha, hhb, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte] at hab; omega
  · simp only [hhb, hhc, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte] at hbc; omega
  · simp only [hha, hhb, hhc, ne_eq, not_true_eq_false, ↓reduceIte] at hab hbc ⊢
    have habGe : 0 ≤ a.tx * b.ty - a.ty * b.tx := by
      by_cases h : a.tx * b.ty - a.ty * b.tx = 0
      · omega
      · simp only [h, not_false_eq_true, ↓reduceIte] at hab; omega
    have hbcGe : 0 ≤ b.tx * c.ty - b.ty * c.tx := by
      by_cases h : b.tx * c.ty - b.ty * c.tx = 0
      · omega
      · simp only [h, not_false_eq_true, ↓reduceIte] at hbc; omega
    have ⟨hacGe, hacEq⟩ := plucker_cross_trans ha.2.2.2 hb.2.2.2 hc.2.2.2
      (by rw [hha, hhb]) (by rw [hhb, hhc]) habGe hbcGe
    by_cases hcz : a.tx * c.ty - a.ty * c.tx = 0
    · have ⟨h1z, h2z⟩ := hacEq hcz
      simp only [h1z, not_true_eq_false, ↓reduceIte] at hab
      simp only [h2z, not_true_eq_false, ↓reduceIte] at hbc
      simp only [hcz, not_true_eq_false, ↓reduceIte]; omega
    · simp only [hcz, not_false_eq_true, ↓reduceIte]; omega

/-- Strict totality of `qssiSectorJetLt`: any two valid sectors are comparable unless they share
both half-plane, exact collinear ray (`cross = 0`), and identical curvature rank `kappa`. -/
public theorem qssiSectorJetLt_total_or_same_jet (a b : QssiSectorModel) :
    qssiSectorJetLt a b ∨ qssiSectorJetLt b a ∨
    (qssiHalfPlane a.tx a.ty = qssiHalfPlane b.tx b.ty ∧
     a.tx * b.ty - a.ty * b.tx = 0 ∧ a.kappa = b.kappa) := by
  unfold qssiSectorJetLt
  by_cases hhp : qssiHalfPlane a.tx a.ty = qssiHalfPlane b.tx b.ty
  · simp only [hhp, ne_eq, not_true_eq_false, ↓reduceIte]
    have hneg : b.tx * a.ty - b.ty * a.tx = -(a.tx * b.ty - a.ty * b.tx) := by grind
    rw [hneg]
    by_cases hc : a.tx * b.ty - a.ty * b.tx = 0
    · simp only [hc, Int.neg_zero, not_true_eq_false, ↓reduceIte]
      by_cases hk : a.kappa < b.kappa
      · exact Or.inl hk
      · by_cases hk2 : b.kappa < a.kappa
        · exact Or.inr (Or.inl hk2)
        · right; right; exact ⟨trivial, trivial, by omega⟩
    · have hnc : -(a.tx * b.ty - a.ty * b.tx) ≠ 0 := by omega
      simp only [hc, hnc, not_false_eq_true, ↓reduceIte]
      by_cases hpos : 0 < a.tx * b.ty - a.ty * b.tx
      · exact Or.inl hpos
      · exact Or.inr (Or.inl (by omega))
  · have hne2 : qssiHalfPlane b.tx b.ty ≠ qssiHalfPlane a.tx a.ty := fun h => hhp h.symm
    simp only [hhp, hne2, ne_eq, not_false_eq_true, ↓reduceIte]
    by_cases hlt : qssiHalfPlane a.tx a.ty < qssiHalfPlane b.tx b.ty
    · exact Or.inl hlt
    · exact Or.inr (Or.inl (by omega))

/-- Pairwise strict monotonicity along any adjacent strictly-ordered chain in `sectors[]`. -/
public theorem qssiSectorJetLt_chain_pairwise_lt
    {sectors : List QssiSectorModel} {secFirst secDeg : Nat}
    (hBound : secFirst + secDeg ≤ sectors.length)
    (hValid : ∀ (k : Nat) (hk : k < secDeg),
      qssiSectorJetValid (sectors[secFirst + k]'(by omega)))
    (hStep : ∀ (k : Nat) (hkn : k + 1 < secDeg),
      qssiSectorJetLt (sectors[secFirst + k]'(by omega))
        (sectors[secFirst + k + 1]'(by omega))) :
    ∀ (i j : Nat) (hi : i < secDeg) (hj : j < secDeg), i < j →
      qssiSectorJetLt (sectors[secFirst + i]'(by omega))
        (sectors[secFirst + j]'(by omega)) := by
  intro i j hi hj hij
  have hd : ∀ (d : Nat) (_ : i + d + 1 < secDeg),
      qssiSectorJetLt (sectors[secFirst + i]'(by omega))
        (sectors[secFirst + (i + d + 1)]'(by omega)) := by
    intro d
    induction d with
    | zero =>
      intro h0
      have hStep0 := hStep i h0
      have hidx : secFirst + i + 1 = secFirst + (i + 0 + 1) := by omega
      simpa [hidx] using hStep0
    | succ d' ih =>
      intro hsucc
      have hprev := ih (by omega)
      have hnxt := hStep (i + d' + 1) (by omega)
      have hidx : secFirst + (i + d' + 1) + 1 = secFirst + (i + (d' + 1) + 1) := by omega
      have hnxt' : qssiSectorJetLt (sectors[secFirst + (i + d' + 1)]'(by omega))
          (sectors[secFirst + (i + (d' + 1) + 1)]'(by omega)) := by
        simpa [hidx] using hnxt
      exact qssiSectorJetLt_trans (hValid i (by omega))
        (hValid (i + d' + 1) (by omega)) (hValid (i + (d' + 1) + 1) (by omega))
        hprev hnxt'
  have hres := hd (j - i - 1) (by omega)
  have hEq : secFirst + (i + (j - i - 1) + 1) = secFirst + j := by omega
  simpa [hEq] using hres

/-- Every SSI branch validated by `QssiOneBranchSectorsOk` has strictly increasing, pairwise
distinct normal-plane knife-edge sectors around the branch. -/
public theorem qssiOneBranchSectors_pairwise_lt
    {sectors : List QssiSectorModel} {secFirst secDeg branchId nCells nFaces : Nat}
    (hOk : QssiOneBranchSectorsOk sectors secFirst secDeg branchId nCells nFaces) :
    ∀ (i j : Nat) (hi : i < secDeg) (hj : j < secDeg), i < j →
      qssiSectorJetLt (sectors[secFirst + i]'(by obtain ⟨_, _, hB, _⟩ := hOk; omega))
        (sectors[secFirst + j]'(by obtain ⟨_, _, hB, _⟩ := hOk; omega)) := by
  obtain ⟨_, _, hB, _, _, _, _, _, hAll, _⟩ := hOk
  exact qssiSectorJetLt_chain_pairwise_lt hB
    (fun k hk => (hAll k hk (by omega)).2.2.2.2.2.2.2.1)
    (fun k hkn => ((hAll k (by omega) (by omega)).2.2.2.2.2.2.2.2 hkn (by omega)).1)

/-! ## 2. Exact Cyclic 3-Cell Parity Theorem (`qssi_cyclic_cell_parity_even`) -/

private theorem ring_trans_prefix_parity (kept : Nat → Bool) (ring : List (Nat × Nat))
    (hLen : 2 ≤ ring.length)
    (hAdj : ∀ (k : Nat) (hkn : k + 1 < ring.length),
      (ring[k]'(by omega)).2 = (ring[k + 1]'hkn).1) :
    ∀ (m : Nat) (hm : 1 ≤ m) (hmLe : m ≤ ring.length),
      qssiRingTransCountPrefix kept ring m % 2 =
        if kept (ring[0]'(by omega)).1 == kept (ring[m - 1]'(by omega)).2 then 0 else 1 := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m' ih =>
    intro _hm hmLe
    cases m' with
    | zero =>
      have h0 : 0 < ring.length := by omega
      simp only [qssiRingTransCountPrefix, Nat.zero_add, Nat.sub_self, List.getElem?_eq_getElem h0]
      cases kept (ring[0]'h0).1 <;> cases kept (ring[0]'h0).2 <;> decide
    | succ m'' =>
      have hih := ih (by omega) (by omega)
      have hidx : m'' + 1 < ring.length := by omega
      have hprev : m'' < ring.length := by omega
      have hadj := hAdj m'' hidx
      have hih' : qssiRingTransCountPrefix kept ring (m'' + 1) % 2 =
          if kept (ring[0]'(by omega)).1 == kept (ring[m'']'hprev).2 then 0 else 1 := by
        simpa [Nat.add_sub_cancel] using hih
      have hlink : kept (ring[m'' + 1]'hidx).1 = kept (ring[m'']'hprev).2 := by
        rw [← hadj]
      rw [qssiRingTransCountPrefix, List.getElem?_eq_getElem hidx]
      simp only [Nat.add_sub_cancel]
      rw [hlink]
      cases hA : kept (ring[0]'(by omega)).1 <;>
        cases hB : kept (ring[m'']'hprev).2 <;>
        cases kept (ring[m'' + 1]'hidx).2 <;>
        simp [hA, hB] at hih' ⊢ <;>
        omega

/-- **Topological 3-Cell Cyclic Parity Theorem (`qssi_cyclic_cell_parity_even`):**
around ANY closed cyclic 3-cell alternation ring (`ring[k].ccw = ring[(k+1)%deg].cw`, `deg ≥ 2`),
for ANY Boolean cell-keep predicate `kept : Nat → Bool`, the number of boundary transitions
`kept(cw) ≠ kept(ccw)` is **ALWAYS EVEN** (`% 2 = 0`)! -/
public theorem qssi_cyclic_cell_parity_even (kept : Nat → Bool) (ring : List (Nat × Nat))
    (hRing : QssiCyclicCellRing ring) :
    qssiRingTransCount kept ring % 2 = 0 := by
  obtain ⟨hLen, hAdj, hWrap⟩ := hRing
  unfold qssiRingTransCount
  have hPar := ring_trans_prefix_parity kept ring hLen hAdj ring.length (by omega) (Nat.le_refl _)
  have hW := hWrap (by omega) (by omega)
  rw [hW] at hPar
  simpa using hPar

private theorem branchBndCount_eq_ringTrans (sectors : List QssiSectorModel)
    (faces : List QssiFaceModel) (cells : List QssiCellModel)
    (secFirst secDeg : Nat)
    (hSecBound : secFirst + secDeg ≤ sectors.length)
    (hMatch : ∀ (k : Nat) (_ : k < secDeg),
      let s := sectors[secFirst + k]'(by omega)
      ∃ (hf : s.faceId < faces.length),
        (faces[s.faceId]'hf).onBoundary =
          if ((cells[s.cellCw]?.map (·.kept)).getD 0 == 1) !=
             ((cells[s.cellCcw]?.map (·.kept)).getD 0 == 1) then 1 else 0) :
    let keptFn : Nat → Bool := fun c => (cells[c]?.map (·.kept)).getD 0 == 1
    let ring : List (Nat × Nat) :=
      (List.range secDeg).map fun k =>
        match sectors[secFirst + k]? with
        | some s => (s.cellCw, s.cellCcw)
        | none => (0, 0)
    ∀ (m : Nat) (_ : m ≤ secDeg),
      qssiBranchBndCountPrefix sectors faces secFirst m =
        qssiRingTransCountPrefix keptFn ring m := by
  intro keptFn ring m
  induction m with
  | zero => intro _; rfl
  | succ m' ih =>
    intro _hm
    have hih := ih (by omega)
    have hidx : secFirst + m' < sectors.length := by omega
    obtain ⟨hf, hEq⟩ := hMatch m' (by omega)
    have hrm : m' < ring.length := by simp [ring]; omega
    have hring_get : ring[m']'hrm =
        ((sectors[secFirst + m']'hidx).cellCw, (sectors[secFirst + m']'hidx).cellCcw) := by
      simp [ring, List.getElem?_eq_getElem hidx]
    simp only [qssiBranchBndCountPrefix, qssiRingTransCountPrefix, hih,
      List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hf,
      List.getElem?_eq_getElem hrm, hring_get]
    exact congrArg (qssiRingTransCountPrefix keptFn ring m' + ·) hEq

/-- **3-Cell Curved 2-Manifold Branch Parity Corollary (`qssi_branch_boundary_parity_even`):**
every SSI branch whose sector ring satisfies cyclic 3-cell alternation (`QssiOneBranchSectorsOk`)
and links consistently to faces extracted from a 3-cell Boolean partition (`QssiCellsBoundaryOk`)
AUTOMATICALLY has an **EVEN** number of incident `on_boundary = 1` faces (closing `Cond4`!). -/
public theorem qssi_branch_boundary_parity_even
    {br : QssiBranchModel} {sectors : List QssiSectorModel}
    {cells : List QssiCellModel} {faces : List QssiFaceModel} {nSurfs op : Nat}
    (hSec : QssiOneBranchSectorsOk sectors br.sectorFirst br.sectorDeg br.branchId
      cells.length faces.length)
    (hCB : QssiCellsBoundaryOk cells faces nSurfs op)
    (hLink : ∀ (k : Nat) (_ : k < br.sectorDeg) (hidx : br.sectorFirst + k < sectors.length),
      let s := sectors[br.sectorFirst + k]'hidx
      ∃ (hf : s.faceId < faces.length),
        let fc := faces[s.faceId]'hf
        (s.orientBit = 0 → s.cellCcw = fc.cellPos ∧ s.cellCw = fc.cellNeg) ∧
        (s.orientBit = 1 → s.cellCw = fc.cellPos ∧ s.cellCcw = fc.cellNeg)) :
    qssiBranchBndCount sectors faces br.sectorFirst br.sectorDeg % 2 = 0 := by
  obtain ⟨hDeg, _, hSecB, _, _, _, _, _, hSecAll, hWrap⟩ := hSec
  obtain ⟨hCellsOk, _, _, _, _, hFacesOk⟩ := hCB
  let keptFn : Nat → Bool := fun c => (cells[c]?.map (·.kept)).getD 0 == 1
  let ring : List (Nat × Nat) :=
    (List.range br.sectorDeg).map fun k =>
      match sectors[br.sectorFirst + k]? with
      | some s => (s.cellCw, s.cellCcw)
      | none => (0, 0)
  have hRingLen : ring.length = br.sectorDeg := by simp [ring]
  have hMatch : ∀ (k : Nat) (hk : k < br.sectorDeg),
      let s := sectors[br.sectorFirst + k]'(by omega)
      ∃ (hf : s.faceId < faces.length),
        (faces[s.faceId]'hf).onBoundary =
          if keptFn s.cellCw != keptFn s.cellCcw then 1 else 0 := by
    intro k hk
    have hidx : br.sectorFirst + k < sectors.length := by omega
    obtain ⟨hf, hO0, hO1⟩ := hLink k hk hidx
    refine ⟨hf, ?_⟩
    have hsOk := hSecAll k hk hidx
    have hOriLe : (sectors[br.sectorFirst + k]'hidx).orientBit ≤ 1 := hsOk.2.2.2.2.2.1
    have hfcOk := hFacesOk _ hf
    have hcp : (faces[(sectors[br.sectorFirst + k]'hidx).faceId]'hf).cellPos < cells.length :=
      hfcOk.2.2.1
    have hcn : (faces[(sectors[br.sectorFirst + k]'hidx).faceId]'hf).cellNeg < cells.length :=
      hfcOk.2.2.2.1
    have hkpLe :
        (cells[(faces[(sectors[br.sectorFirst + k]'hidx).faceId]'hf).cellPos]'hcp).kept ≤ 1 :=
      (hCellsOk.2.2.2 _ hcp).2.2.2.1
    have hknLe :
        (cells[(faces[(sectors[br.sectorFirst + k]'hidx).faceId]'hf).cellNeg]'hcn).kept ≤ 1 :=
      (hCellsOk.2.2.2 _ hcn).2.2.2.1
    have ⟨hEqCase, hNeCase⟩ := hfcOk.2.2.2.2.2.2.2.2.2 hcp hcn
    by_cases hO : (sectors[br.sectorFirst + k]'hidx).orientBit = 0
    · obtain ⟨hccw, hcw⟩ := hO0 hO
      simp only [keptFn, hccw, hcw, List.getElem?_eq_getElem hcp, List.getElem?_eq_getElem hcn,
        Option.map_some, Option.getD_some]
      by_cases hkEq :
          (cells[(faces[(sectors[br.sectorFirst + k]'hidx).faceId]'hf).cellPos]'hcp).kept =
          (cells[(faces[(sectors[br.sectorFirst + k]'hidx).faceId]'hf).cellNeg]'hcn).kept
      · rw [(hEqCase hkEq).1, hkEq]; simp
      · rw [(hNeCase hkEq).1]
        have h1 :
            (((cells[(faces[(sectors[br.sectorFirst + k]'hidx).faceId]'hf).cellNeg]'hcn).kept
                == 1) !=
             ((cells[(faces[(sectors[br.sectorFirst + k]'hidx).faceId]'hf).cellPos]'hcp).kept
                == 1)) = true := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkpLe with hp | hp <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hknLe with hn | hn <;>
            simp [hp, hn] at hkEq ⊢
        rw [h1]; rfl
    · have hO' : (sectors[br.sectorFirst + k]'hidx).orientBit = 1 := by omega
      obtain ⟨hcw, hccw⟩ := hO1 hO'
      simp only [keptFn, hccw, hcw, List.getElem?_eq_getElem hcp, List.getElem?_eq_getElem hcn,
        Option.map_some, Option.getD_some]
      by_cases hkEq :
          (cells[(faces[(sectors[br.sectorFirst + k]'hidx).faceId]'hf).cellPos]'hcp).kept =
          (cells[(faces[(sectors[br.sectorFirst + k]'hidx).faceId]'hf).cellNeg]'hcn).kept
      · rw [(hEqCase hkEq).1, hkEq]; simp
      · rw [(hNeCase hkEq).1]
        have h1 :
            (((cells[(faces[(sectors[br.sectorFirst + k]'hidx).faceId]'hf).cellPos]'hcp).kept
                == 1) !=
             ((cells[(faces[(sectors[br.sectorFirst + k]'hidx).faceId]'hf).cellNeg]'hcn).kept
                == 1)) = true := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkpLe with hp | hp <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hknLe with hn | hn <;>
            simp [hp, hn] at hkEq ⊢
        rw [h1]; rfl
  have hCountEq : qssiBranchBndCount sectors faces br.sectorFirst br.sectorDeg =
      qssiRingTransCount keptFn ring := by
    unfold qssiBranchBndCount qssiRingTransCount
    rw [hRingLen]
    exact branchBndCount_eq_ringTrans sectors faces cells br.sectorFirst br.sectorDeg
      hSecB hMatch br.sectorDeg (Nat.le_refl _)
  rw [hCountEq]
  apply qssi_cyclic_cell_parity_even keptFn ring
  refine ⟨by rw [hRingLen]; exact hDeg, fun k hkn => ?_, fun hlast h0 => ?_⟩
  · have hkn' : k + 1 < br.sectorDeg := by omega
    have hi1 : br.sectorFirst + k < sectors.length := by omega
    have hi2 : br.sectorFirst + (k + 1) < sectors.length := by omega
    have hstep := ((hSecAll k (by omega) hi1).2.2.2.2.2.2.2.2 hkn' (by omega)).2
    simp only [ring, List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2]
    simpa [Nat.add_assoc] using hstep
  · have hiL : br.sectorFirst + (br.sectorDeg - 1) < sectors.length := by omega
    have hi0 : br.sectorFirst < sectors.length := by omega
    have hW := hWrap (by omega) hi0
    have hEqIdx : br.sectorFirst + (br.sectorDeg - 1) = br.sectorFirst + br.sectorDeg - 1 := by
      omega
    simp only [ring, hRingLen, List.getElem_map, List.getElem_range, Nat.add_zero,
      List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hi0]
    simpa [hEqIdx] using hW

/-! ## 3. Exact 2-Chain Internal-Wall Flux Cancellation & Conservation -/

/-- **2-Chain Internal-Wall Flux Cancellation (`qssi_internal_wall_flux_cancel`):**
for any certified 3D face `fc`, the summed 2-chain boundary flux across its two adjacent 3-cells
equals the exact extracted boundary face flux (internal `kept-kept` walls cancel identically to `0`,
and outward boundary faces carry exact signed flux `±fluxVal` matching `flip`). -/
public theorem qssi_internal_wall_flux_cancel
    {cells : List QssiCellModel} {nSurfs op f : Nat} {fc : QssiFaceModel}
    (hCells : QssiCellsOk cells op)
    (hFace : QssiFaceBoundaryOk cells nSurfs f fc) (fluxVal : CReal) :
    qssiCellFaceFlux cells fc fluxVal = qssiExtractedFaceFlux fc fluxVal := by
  have hcp : fc.cellPos < cells.length := hFace.2.2.1
  have hcn : fc.cellNeg < cells.length := hFace.2.2.2.1
  have hkpLe : (cells[fc.cellPos]'hcp).kept ≤ 1 := (hCells.2.2.2 _ hcp).2.2.2.1
  have hknLe : (cells[fc.cellNeg]'hcn).kept ≤ 1 := (hCells.2.2.2 _ hcn).2.2.2.1
  have ⟨hEqCase, hNeCase⟩ := hFace.2.2.2.2.2.2.2.2.2 hcp hcn
  unfold qssiCellFaceFlux qssiExtractedFaceFlux
  rw [List.getElem?_eq_getElem hcp, List.getElem?_eq_getElem hcn]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkpLe with hp0 | hp1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hknLe with hn0 | hn1
  · have h0 := (hEqCase (by omega)).1
    simp only [hp0, hn0, h0, Nat.zero_ne_one, ↓reduceIte]
    exact CReal.add_zero (0 : CReal)
  · have ⟨hob, hfl, _⟩ := hNeCase (by omega)
    simp only [hp0, hn1, hob, hfl, Nat.zero_ne_one, ↓reduceIte]
    exact CReal.add_zero fluxVal
  · have ⟨hob, hfl, _⟩ := hNeCase (by omega)
    simp only [hp1, hn0, hob, hfl, Nat.zero_ne_one, ↓reduceIte]
    exact CReal.zero_add (-fluxVal)
  · have h0 := (hEqCase (by omega)).1
    simp only [hp1, hn1, h0, Nat.zero_ne_one, ↓reduceIte]
    exact CReal.add_neg_cancel fluxVal

/-- **Global 2-Chain Flux Conservation (`qssi_total_2chain_flux_conservation`):**
the total 2-chain flux summed over all kept 3-cells equals the exact total flux summed over the
extracted oriented boundary faces (every internal `kept-kept` wall cancels identically!). -/
public theorem qssi_total_2chain_flux_conservation
    {cells : List QssiCellModel} {faces : List QssiFaceModel} {nSurfs op : Nat}
    (hCB : QssiCellsBoundaryOk cells faces nSurfs op) (fluxFn : QssiFaceModel → CReal) :
    qssiTotalCellsFlux cells fluxFn faces = qssiTotalBoundaryFlux fluxFn faces := by
  obtain ⟨hCells, _, _, _, _, hFaces⟩ := hCB
  have hAll : ∀ fc ∈ faces, qssiCellFaceFlux cells fc (fluxFn fc) =
      qssiExtractedFaceFlux fc (fluxFn fc) := by
    intro fc hmem
    obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hmem
    exact qssi_internal_wall_flux_cancel hCells (hFaces f hf) (fluxFn (faces[f]'hf))
  have hGo : ∀ (fs : List QssiFaceModel),
      (∀ fc ∈ fs, qssiCellFaceFlux cells fc (fluxFn fc) = qssiExtractedFaceFlux fc (fluxFn fc)) →
      qssiTotalCellsFlux cells fluxFn fs = qssiTotalBoundaryFlux fluxFn fs := by
    intro fs
    induction fs with
    | nil => intro _; rfl
    | cons fc rest ih =>
      intro hF
      unfold qssiTotalCellsFlux qssiTotalBoundaryFlux
      rw [hF fc List.mem_cons_self, ih (fun x hx => hF x (List.mem_cons_of_mem _ hx))]
  exact hGo faces hAll

/-! ## 4. Exact `Set3` 3-Cell Boolean Partition Soundness -/

/-- **Exact `Set3` 3-Cell Boolean Partition Theorem (`qssi_3cell_boolean_set3_exact`):**
for ANY pairwise-disjoint 3-cell decomposition `cellRegion : Nat → Set3` certified by
`QssiCellsOk cells op`, the union of kept 3-cells equals the EXACT point-set Boolean combination
`qssiSet3Op op (⋃_{c : inA} cellRegion c) (⋃_{c : inB} cellRegion c)`! -/
public theorem qssi_3cell_boolean_set3_exact
    {cells : List QssiCellModel} {op : Nat} {cellRegion : Nat → Set3}
    (hCells : QssiCellsOk cells op)
    (hDisj : QssiCellsDisjoint cells.length cellRegion) :
    SetEq3
      (qssiSelectedCellsSet3 cells cellRegion (fun c => c.kept = 1))
      (qssiSet3Op op
        (qssiSelectedCellsSet3 cells cellRegion (fun c => c.inA = 1))
        (qssiSelectedCellsSet3 cells cellRegion (fun c => c.inB = 1))) := by
  obtain ⟨_, _, hop, hCellAll⟩ := hCells
  intro p
  have hUniq : ∀ {c1 c2 : Nat}, c1 < cells.length → c2 < cells.length →
      cellRegion c1 p → cellRegion c2 p → c1 = c2 := by
    intro c1 c2 h1 h2 hp1 hp2
    apply Classical.byContradiction; intro hne
    exact hDisj c1 c2 h1 h2 hne p hp1 hp2
  unfold qssiSet3Op qssiSelectedCellsSet3
  by_cases hop0 : op = 0
  · subst hop0
    simp only [↓reduceIte]
    constructor
    · rintro ⟨c, hc, hkp, hp⟩
      have hbt := (hCellAll c hc).2.2.2.2.2.2.2.2.2
      unfold qssiBoolOpBit at hbt
      simp only [↓reduceIte] at hbt
      rw [hkp] at hbt
      split at hbt
      · rename_i hor
        rcases hor with ha | hb
        · exact Or.inl ⟨c, hc, ha, hp⟩
        · exact Or.inr ⟨c, hc, hb, hp⟩
      · omega
    · rintro (⟨c, hc, ha, hp⟩ | ⟨c, hc, hb, hp⟩)
      · have hbt := (hCellAll c hc).2.2.2.2.2.2.2.2.2
        unfold qssiBoolOpBit at hbt
        exact ⟨c, hc, by simp [ha] at hbt; exact hbt, hp⟩
      · have hbt := (hCellAll c hc).2.2.2.2.2.2.2.2.2
        unfold qssiBoolOpBit at hbt
        exact ⟨c, hc, by simp [hb] at hbt; exact hbt, hp⟩
  · by_cases hop1 : op = 1
    · subst hop1
      simp only [Nat.one_ne_zero, ↓reduceIte]
      constructor
      · rintro ⟨c, hc, hkp, hp⟩
        have hbt := (hCellAll c hc).2.2.2.2.2.2.2.2.2
        unfold qssiBoolOpBit at hbt
        simp only [Nat.one_ne_zero, ↓reduceIte] at hbt
        rw [hkp] at hbt
        split at hbt
        · rename_i hand
          exact ⟨⟨c, hc, hand.1, hp⟩, ⟨c, hc, hand.2, hp⟩⟩
        · omega
      · rintro ⟨⟨c1, hc1, ha, hp1⟩, ⟨c2, hc2, hb, hp2⟩⟩
        have hEq := hUniq hc1 hc2 hp1 hp2
        subst hEq
        have hbt := (hCellAll c1 hc1).2.2.2.2.2.2.2.2.2
        unfold qssiBoolOpBit at hbt
        exact ⟨c1, hc1, by simp [ha, hb] at hbt; exact hbt, hp1⟩
    · have hop2 : op = 2 := by omega
      subst hop2
      simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      constructor
      · rintro ⟨c, hc, hkp, hp⟩
        have hbt := (hCellAll c hc).2.2.2.2.2.2.2.2.2
        unfold qssiBoolOpBit at hbt
        simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hbt
        rw [hkp] at hbt
        split at hbt
        · rename_i hand
          refine ⟨⟨c, hc, hand.1, hp⟩, ?_⟩
          rintro ⟨c2, hc2, hb2, hp2⟩
          have hEq := hUniq hc hc2 hp hp2
          subst hEq; omega
        · omega
      · rintro ⟨⟨c, hc, ha, hp⟩, hnb⟩
        have hbLe := (hCellAll c hc).2.2.1
        have hb0 : (cells[c]'hc).inB = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbLe with h0 | h1
          · exact h0
          · exact absurd ⟨c, hc, h1, hp⟩ hnb
        have hbt := (hCellAll c hc).2.2.2.2.2.2.2.2.2
        unfold qssiBoolOpBit at hbt
        exact ⟨c, hc, by simp [ha, hb0] at hbt; exact hbt, hp⟩

/-- **Unbounded Outer Cell Exclusion (`qssi_unbounded_cell0_outside`):**
every point lying in the unique unbounded outer cell (`cell 0`) is excluded from solid A,
solid B, and the kept Boolean solid. -/
public theorem qssi_unbounded_cell0_outside
    {cells : List QssiCellModel} {op : Nat} {cellRegion : Nat → Set3}
    (hCells : QssiCellsOk cells op)
    (hDisj : QssiCellsDisjoint cells.length cellRegion)
    {p : Pt3} (hp0 : cellRegion 0 p) :
    ¬ qssiSelectedCellsSet3 cells cellRegion (fun c => c.inA = 1) p ∧
    ¬ qssiSelectedCellsSet3 cells cellRegion (fun c => c.inB = 1) p ∧
    ¬ qssiSelectedCellsSet3 cells cellRegion (fun c => c.kept = 1) p := by
  obtain ⟨hLen, _, _, hAll⟩ := hCells
  have h0 : 0 < cells.length := by omega
  have ⟨_, ha0, hb0, hk0⟩ := (hAll 0 h0).2.2.2.2.2.2.2.1 rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, hc, hca, hpc⟩
    by_cases hcz : c = 0
    · subst hcz; omega
    · exact hDisj 0 c h0 hc (fun h => hcz h.symm) p hp0 hpc
  · rintro ⟨c, hc, hcb, hpc⟩
    by_cases hcz : c = 0
    · subst hcz; omega
    · exact hDisj 0 c h0 hc (fun h => hcz h.symm) p hp0 hpc
  · rintro ⟨c, hc, hck, hpc⟩
    by_cases hcz : c = 0
    · subst hcz; omega
    · exact hDisj 0 c h0 hc (fun h => hcz h.symm) p hp0 hpc

/-! ## 5. Exact Real Surface Parameter Positivity & Composite Soundness -/

private theorem creal_ofRat_lt_of_rat_lt {p q : Rat} (h : p < q) :
    CReal.ofRat p < CReal.ofRat q := by
  refine ⟨(CReal.ofRat_le_iff p q).mpr (by grind), fun heq => ?_⟩
  have hge : q ≤ p := (CReal.ofRat_le_iff q p).mp (heq ▸ CReal.le_refl _)
  grind

private theorem rat_div_pos_of_int_nat {a : Int} {d : Nat} (ha : 0 < a) (hd : 0 < d) :
    (0 : Rat) < (a : Rat) / (d : Rat) := by
  have hd_pos : (0 : Rat) < (d : Rat) := by
    have : (0 : Rat) = ((0 : Nat) : Rat) := rfl
    rw [this]; exact Rat.natCast_lt_natCast.mpr hd
  have ha_pos : (0 : Rat) < (a : Rat) := by
    have : (0 : Rat) = ((0 : Int) : Rat) := rfl
    rw [this]; exact Rat.intCast_lt_intCast.mpr ha
  have hinv : (0 : Rat) < (d : Rat)⁻¹ := by
    apply Classical.byContradiction; intro hle
    have hmul : (d : Rat) * (d : Rat)⁻¹ ≤ (0 : Rat) := by
      have : (d : Rat)⁻¹ ≤ 0 := by grind
      have := Rat.mul_le_mul_of_nonneg_left this (by grind : (0 : Rat) ≤ (d : Rat))
      grind
    have h1 : (d : Rat) * (d : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    grind
  rw [Rat.div_def]
  exact Rat.mul_pos ha_pos hinv

private theorem rat_div_lt_div_of_int_nat {a b : Int} {d : Nat} (hab : a < b) (hd : 0 < d) :
    (a : Rat) / (d : Rat) < (b : Rat) / (d : Rat) := by
  have hpos := rat_div_pos_of_int_nat (show 0 < b - a by omega) hd
  have hcast : ((b - a : Int) : Rat) = (b : Rat) - (a : Rat) := Rat.intCast_sub b a
  rw [hcast, Rat.div_def] at hpos
  rw [Rat.div_def, Rat.div_def]
  grind

/-- **Exact `CReal` Implicit Surface Parameter Validity (`qssi_surf_params_valid_real`):**
bridges certified `QssiSurfEntryOk` integer/scaled parameters directly into strict `CReal`
positivity (`0 < R` for cylinder/sphere, `0 < k_num, 0 < k_den` for cone, and non-spindle
`0 < r < R` for ring torus — directly matching `CurvedBridgeCylSphere` & `CurvedBridgeTorus`!). -/
public theorem qssi_surf_params_valid_real {i : Nat} {s : QssiSurfModel}
    (hs : QssiSurfEntryOk i s) :
    ((s.kind = qssiSurfCylinder ∨ s.kind = qssiSurfSphere) →
      (0 : CReal) < qssiParamReal s.param1 s.denom) ∧
    (s.kind = qssiSurfCone →
      (0 : CReal) < qssiParamReal s.param1 s.denom ∧
      (0 : CReal) < qssiParamReal s.param2 s.denom) ∧
    (s.kind = qssiSurfTorus →
      (0 : CReal) < qssiParamReal s.param2 s.denom ∧
      qssiParamReal s.param2 s.denom < qssiParamReal s.param1 s.denom) := by
  have hden : 0 < s.denom := by have := hs.2.2.2.2.2.2.2.2.2.1; omega
  have hzero : (0 : CReal) = CReal.ofRat 0 := rfl
  refine ⟨fun hcs => ?_, fun hco => ?_, fun hto => ?_⟩
  · have hp1 : 0 < s.param1 := hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hcs
    unfold qssiParamReal; rw [hzero]
    exact creal_ofRat_lt_of_rat_lt (rat_div_pos_of_int_nat hp1 hden)
  · have ⟨hp1, hp2⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hco
    unfold qssiParamReal; rw [hzero]
    exact ⟨creal_ofRat_lt_of_rat_lt (rat_div_pos_of_int_nat hp1 hden),
           creal_ofRat_lt_of_rat_lt (rat_div_pos_of_int_nat hp2 hden)⟩
  · have ⟨hp2, hlt⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hto
    unfold qssiParamReal
    exact ⟨by rw [hzero]; exact creal_ofRat_lt_of_rat_lt (rat_div_pos_of_int_nat hp2 hden),
           creal_ofRat_lt_of_rat_lt (rat_div_lt_div_of_int_nat hlt hden)⟩

/-- **Top-Level Composite 3D Quadric/Torus SSI Soundness (`qssi_all_sound`):**
combines `QssiAllOk` into real surface positivity across all curved surface kinds
(cylinder/sphere `0 < R`, cone `0 < k_num, 0 < k_den`, non-spindle ring torus `0 < r < R`),
strict pairwise cyclic knife-edge sector ordering around every SSI branch, even 2-manifold
boundary parity around every curved SSI branch, exact 2-chain internal-wall flux conservation
over `CReal`, and exact `Set3` 3-cell Boolean union equality! -/
public theorem qssi_all_sound
    {meta_ : QssiCertMetaModel}
    {surfs : List QssiSurfModel} {verts : List QssiVertModel}
    {branches : List QssiBranchModel} {sectors : List QssiSectorModel}
    {cells : List QssiCellModel} {faces : List QssiFaceModel}
    (hAll : QssiAllOk meta_ surfs verts branches sectors cells faces) :
    (∀ (i : Nat) (hi : i < surfs.length),
      (((surfs[i]'hi).kind = qssiSurfCylinder ∨ (surfs[i]'hi).kind = qssiSurfSphere) →
        (0 : CReal) < qssiParamReal (surfs[i]'hi).param1 (surfs[i]'hi).denom) ∧
      ((surfs[i]'hi).kind = qssiSurfCone →
        (0 : CReal) < qssiParamReal (surfs[i]'hi).param1 (surfs[i]'hi).denom ∧
        (0 : CReal) < qssiParamReal (surfs[i]'hi).param2 (surfs[i]'hi).denom) ∧
      ((surfs[i]'hi).kind = qssiSurfTorus →
        (0 : CReal) < qssiParamReal (surfs[i]'hi).param2 (surfs[i]'hi).denom ∧
        qssiParamReal (surfs[i]'hi).param2 (surfs[i]'hi).denom <
          qssiParamReal (surfs[i]'hi).param1 (surfs[i]'hi).denom)) ∧
    (∀ (b : Nat) (hb : b < branches.length) (i j : Nat),
      i < (branches[b]'hb).sectorDeg → j < (branches[b]'hb).sectorDeg → i < j →
      ∀ (hi : (branches[b]'hb).sectorFirst + i < sectors.length)
        (hj : (branches[b]'hb).sectorFirst + j < sectors.length),
        qssiSectorJetLt (sectors[(branches[b]'hb).sectorFirst + i]'hi)
          (sectors[(branches[b]'hb).sectorFirst + j]'hj)) ∧
    (∀ (b : Nat) (hb : b < branches.length),
      qssiBranchBndCount sectors faces (branches[b]'hb).sectorFirst
        (branches[b]'hb).sectorDeg % 2 = 0) ∧
    (∀ (fluxFn : QssiFaceModel → CReal),
      qssiTotalCellsFlux cells fluxFn faces = qssiTotalBoundaryFlux fluxFn faces) ∧
    (∀ (cellRegion : Nat → Set3), QssiCellsDisjoint cells.length cellRegion →
      SetEq3
        (qssiSelectedCellsSet3 cells cellRegion (fun c => c.kept = 1))
        (qssiSet3Op meta_.op
          (qssiSelectedCellsSet3 cells cellRegion (fun c => c.inA = 1))
          (qssiSelectedCellsSet3 cells cellRegion (fun c => c.inB = 1)))) := by
  obtain ⟨_, _, _, _, _, _, _, _, hSurfs, _, hEdgeSec, hCB, hPar⟩ := hAll
  refine ⟨fun i hi => qssi_surf_params_valid_real (hSurfs.2.2 i hi),
    fun b hb i j hiDeg hjDeg hij _ _ =>
      qssiOneBranchSectors_pairwise_lt (hEdgeSec.2.2.2.2.2.2.2.2.1 b hb).2.2.2 i j hiDeg hjDeg hij,
    fun b hb => (hPar.2.2.2.2.2.2.1 b hb).2.2.2.2.2.2.2.2.2.2,
    fun fluxFn => qssi_total_2chain_flux_conservation hCB fluxFn,
    fun cellRegion hDisj => qssi_3cell_boolean_set3_exact hCB.1 hDisj⟩

/-! ## 6. `<= std3` Compile-Time Axiom Guards (`100%` of Public Declarations) -/

#assert_std3 qssiSectorJetLt_cross_in_i64
#assert_std3 qssiSectorJetLt_irrefl
#assert_std3 qssiSectorJetLt_asymm
#assert_std3 qssiSectorJetLt_trans
#assert_std3 qssiSectorJetLt_total_or_same_jet
#assert_std3 qssiSectorJetLt_chain_pairwise_lt
#assert_std3 qssiOneBranchSectors_pairwise_lt
#assert_std3 qssi_cyclic_cell_parity_even
#assert_std3 qssi_branch_boundary_parity_even
#assert_std3 qssi_internal_wall_flux_cancel
#assert_std3 qssi_total_2chain_flux_conservation
#assert_std3 qssi_3cell_boolean_set3_exact
#assert_std3 qssi_unbounded_cell0_outside
#assert_std3 qssi_surf_params_valid_real
#assert_std3 qssi_all_sound

end LeanQbe.T.Examples.BRep.Proofs
