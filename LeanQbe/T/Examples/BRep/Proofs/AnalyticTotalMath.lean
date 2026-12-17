/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.QuadricSsi
public import LeanQbe.T.Examples.BRep.Ref.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Spec.AnalyticTotal
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Mathematical Soundness & Conditional Geometric Totality (`BRep/Proofs/AnalyticTotalMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` `admit`, `0` ISA imports, `0` `RealGrind`/`CReal.pow`,
`100%` `#assert_std3`) mathematical foundations for Track `T2b` (`NativeBRepAnalyticTotal`):
1. **Arbitrary-Order (`jet_ord <= 8`) Local Contact-Jet Strict Total Order**:
   `atotalJetLt_cross_in_i64`, `atotalJetLt_irrefl`, `atotalJetLt_asymm`, `atotalJetLt_trans`,
   `atotalJetLt_total_or_same_jet`, `atotal_jet_lt_strict_order`, `atotal_jet_lt_generalizes_qssi`,
   and `atotal_jet_order_higher_separates`.
2. **In-Place Arbitrary-Order Jet Sorter Correctness**:
   `atotal_sort_jet_sectors_sorted_perm` and `atotal_sort_jet_sectors_total`.
3. **Exact 3D Collins CAD Requicha Regularization over `Set3` (`CReal³`)**:
   `atotal_regularize_unbounded_outside`, `atotal_regularize_open_cell_keep`,
   `atotal_regularize_low_cell_closure`, and `atotal_regularize_kills_zero_measure_artifacts`.
4. **2-Chain Flux Cancellation, Even Parity, `2k`-Sheet Pinch Twin Involution, & Triple-Surface
   (`d >= 3`) Vertex-Star Link Balance**:
   `atotal_extract_boundary_flux_cancel`, `atotal_branch_even_parity`,
   `atotal_pinch_twins_involution`, and `atotal_triple_vertex_star_balanced`.
5. **Flagship Conditional Geometric Totality Theorem**:
   `analyticTotal_conditional_totality_set3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 0. Local `noncomputable` `Lean.Grind` Ordered-Field Setup (`0` `CReal.pow`) -/

private noncomputable def atCRealPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * atCRealPowNC x n

private noncomputable def atCRealZPowNC (x : CReal) : Int → CReal
  | .ofNat n => atCRealPowNC x n
  | .negSucc n => (atCRealPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨atCRealPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨atCRealZPowNC⟩

private theorem at_zpow_neg (a : CReal) (n : Int) :
    atCRealZPowNC a (-n) = (atCRealZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k =>
      cases k with
      | zero =>
          have h := CReal.mul_inv_cancel CReal.one_ne_zero; rw [CReal.one_mul] at h; exact h.symm
      | succ _ => rfl
  | negSucc j =>
      let b := atCRealPowNC a (j + 1); show b = b⁻¹⁻¹
      by_cases hb : b = 0
      · rw [hb, CReal.inv_zero, CReal.inv_zero]
      · have hne : b⁻¹ ≠ 0 := fun h0 => by
          have h := CReal.mul_inv_cancel hb; rw [h0, CReal.mul_zero] at h
          exact CReal.one_ne_zero h.symm
        have h2 := congrArg (b * ·) (CReal.mul_inv_cancel hne)
        rw [← CReal.mul_assoc, CReal.mul_inv_cancel hb, CReal.one_mul, CReal.mul_one] at h2
        exact h2.symm

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero
  pow_zero _ := rfl; pow_succ a n := CReal.mul_comm a (atCRealPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv; zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero; mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (atCRealPowNC a n)
  zpow_neg := at_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl
  le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm
  le_total := CReal.le_total

private theorem at_lt_iff (a b : CReal) : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem at_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  ⟨(CReal.ofRat_le_iff 0 1).mpr (by decide), CReal.one_ne_zero.symm⟩

private local instance : Std.LawfulOrderLT CReal where
  lt_iff := at_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private theorem at_mul_lt_of_pos_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem at_mul_lt_of_pos_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]
  exact at_mul_lt_of_pos_left h hc

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := at_zero_lt_one
  mul_lt_mul_of_pos_left := at_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := at_mul_lt_of_pos_right

private theorem at_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by have := at_mul_lt_of_pos_right ha hb; grind

private theorem at_half_pos {r : CReal} (hr : (0 : CReal) < r) : (0 : CReal) < r / (2 : CReal) := by
  grind

private theorem at_inv_pos {b : CReal} (hb : (0 : CReal) < b) : (0 : CReal) < b⁻¹ :=
  (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := b)).mpr hb

private theorem at_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by rw [CReal.div_eq_mul_inv]; exact at_mul_pos ha (at_inv_pos hb)

private theorem at_div_mul_cancel {a b : CReal} (hb : b ≠ 0) : a / b * b = a := by
  rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b, CReal.mul_inv_cancel hb,
    CReal.mul_one]

private theorem at_distSq_nonneg (p q : Pt3) : (0 : CReal) ≤ distSq p q := by
  unfold distSq
  have := CReal.sq_nonneg (p.1 - q.1); have := CReal.sq_nonneg (p.2.1 - q.2.1)
  have := CReal.sq_nonneg (p.2.2 - q.2.2); grind

private theorem at_ball_self {p : Pt3} {r : CReal} (hr : (0 : CReal) < r) : Ball p r p := by
  unfold Ball distSq; have := at_mul_pos hr hr; grind

private theorem at_ball_mono {p q : Pt3} {r1 r2 : CReal}
    (hr1 : (0 : CReal) ≤ r1) (hle : r1 ≤ r2) (h : Ball p r1 q) : Ball p r2 q := by
  unfold Ball at h ⊢
  have := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hr1)
    (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr1 hle))
  grind

private theorem at_ball_triangle_half {p q z : Pt3} {r : CReal}
    (_hr : (0 : CReal) < r) (hpq : Ball p (r / (2 : CReal)) q)
    (hqz : Ball q (r / (2 : CReal)) z) : Ball p r z := by
  unfold Ball distSq at hpq hqz ⊢
  have := CReal.sq_nonneg ((p.1 - q.1) - (q.1 - z.1))
  have := CReal.sq_nonneg ((p.2.1 - q.2.1) - (q.2.1 - z.2.1))
  have := CReal.sq_nonneg ((p.2.2 - q.2.2) - (q.2.2 - z.2.2)); grind

private theorem at_ball_sub_ball {p q : Pt3} {r : CReal}
    (hr : (0 : CReal) < r) (hq : Ball p r q) :
    ∃ δ : CReal, (0 : CReal) < δ ∧ ∀ z : Pt3, Ball q δ z → Ball p r z := by
  unfold Ball at hq ⊢
  by_cases hd0 : distSq p q = 0
  · have hpq : p = q := by
      unfold distSq at hd0
      have := CReal.sq_nonneg (p.1 - q.1); have := CReal.sq_nonneg (p.2.1 - q.2.1)
      have := CReal.sq_nonneg (p.2.2 - q.2.2)
      have sq0 : ∀ x : CReal, x * x = 0 → x = 0 := fun _ hx =>
        (CReal.mul_eq_zero_iff.mp hx).elim id id
      have h1 := sq0 (p.1 - q.1) (by grind); have h2 := sq0 (p.2.1 - q.2.1) (by grind)
      have h3 := sq0 (p.2.2 - q.2.2) (by grind)
      rcases p with ⟨px, py, pz⟩; rcases q with ⟨qx, qy, qz⟩; simp only at h1 h2 h3
      rw [show px = qx by grind, show py = qy by grind, show pz = qz by grind]
    subst hpq; exact ⟨r, hr, fun _ hz => hz⟩
  · have hdpos : (0 : CReal) < distSq p q := ⟨at_distSq_nonneg p q, fun h => hd0 h.symm⟩
    let d := distSq p q; let gap := r * r - d
    have hgap : (0 : CReal) < gap := by dsimp only [gap, d]; grind
    let lam := gap / ((2 : CReal) * d)
    have h2d : (0 : CReal) < (2 : CReal) * d := at_mul_pos (by grind) hdpos
    have hlam : (0 : CReal) < lam := at_div_pos hgap h2d
    let c2 : CReal := 1 + 1 / lam
    have hc2 : (0 : CReal) < c2 := by
      have := at_div_pos at_zero_lt_one hlam; dsimp [c2]; grind
    let K := (gap / (2 : CReal)) / c2
    have hK : (0 : CReal) < K := at_div_pos (at_half_pos hgap) hc2
    obtain ⟨δ, hδpos, hδsq⟩ : ∃ δ : CReal, (0 : CReal) < δ ∧ δ * δ ≤ K := by
      rcases CReal.le_total K 1 with hK1 | h1K
      · refine ⟨K, hK, ?_⟩
        have := CReal.mul_le_mul_of_nonneg_right hK1 hK.1; rwa [CReal.one_mul] at this
      · exact ⟨1, at_zero_lt_one, by rwa [CReal.one_mul]⟩
    refine ⟨δ, hδpos, fun z hz => ?_⟩
    have hwt : ∀ a b : CReal, (a + b) * (a + b) ≤ (1 + lam) * (a * a) + c2 * (b * b) := by
      intro a b
      have hnn := CReal.mul_nonneg (CReal.sq_nonneg (lam * a - b)) (at_inv_pos hlam).1
      have hcan : lam * lam⁻¹ = 1 := CReal.mul_inv_cancel hlam.2.symm
      dsimp only [c2]; rw [CReal.div_eq_mul_inv, CReal.one_mul]
      have hid : (1 + lam) * (a * a) + (1 + lam⁻¹) * (b * b) - (a + b) * (a + b) =
          (lam * a - b) * (lam * a - b) * lam⁻¹ := by
        calc (1 + lam) * (a * a) + (1 + lam⁻¹) * (b * b) - (a + b) * (a + b)
            = (lam * lam⁻¹) * (lam * (a * a)) - (2 : CReal) * (lam * lam⁻¹) * (a * b) +
              (b * b) * lam⁻¹ := by rw [hcan]; grind
          _ = (lam * a - b) * (lam * a - b) * lam⁻¹ := by grind
      grind
    have htri : distSq p z ≤ (1 + lam) * d + c2 * distSq q z := by
      dsimp only [d]; unfold distSq
      have := hwt (p.1 - q.1) (q.1 - z.1); have := hwt (p.2.1 - q.2.1) (q.2.1 - z.2.1)
      have := hwt (p.2.2 - q.2.2) (q.2.2 - z.2.2)
      rw [show p.1 - z.1 = (p.1 - q.1) + (q.1 - z.1) by grind,
        show p.2.1 - z.2.1 = (p.2.1 - q.2.1) + (q.2.1 - z.2.1) by grind,
        show p.2.2 - z.2.2 = (p.2.2 - q.2.2) + (q.2.2 - z.2.2) by grind]; grind
    have hlam_d : lam * d = gap / (2 : CReal) := by
      have hcan := at_div_mul_cancel (a := gap) h2d.2.symm; dsimp only [lam] at hcan ⊢; grind
    have hmul : c2 * distSq q z < c2 * K := at_mul_lt_of_pos_left (by grind) hc2
    rw [show c2 * K = gap / (2 : CReal) by
      dsimp only [K]; rw [CReal.mul_comm, at_div_mul_cancel hc2.2.symm]] at hmul
    dsimp only [gap] at hlam_d hmul ⊢; grind

private theorem at_exists_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b :=
  (CReal.le_total a b).elim (fun h => ⟨a, ha, CReal.le_refl a, h⟩)
    (fun h => ⟨b, hb, h, CReal.le_refl b⟩)

private theorem at_not_closure_iff {K : Set3} {p : Pt3} :
    ¬ Closure K p ↔ ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3, Ball p r q → ¬ K q :=
  ⟨fun hnc => Classical.byContradiction fun hno => hnc fun r hr => Classical.byContradiction
    fun hnone => hno ⟨r, hr, fun q hq hKq => hnone ⟨q, hq, hKq⟩⟩,
   fun ⟨r, hr, hout⟩ hc => let ⟨q, hq, hKq⟩ := hc r hr; hout q hq hKq⟩

private theorem at_interior_subset {S : Set3} {p : Pt3} (h : Interior S p) : S p :=
  let ⟨_, hr, hsub⟩ := h; hsub p (at_ball_self hr)

private theorem at_subset_closure {S : Set3} {p : Pt3} (h : S p) : Closure S p :=
  fun _ hr => ⟨p, at_ball_self hr, h⟩

private theorem at_interior_mono {S T : Set3} (hsub : ∀ p, S p → T p) {p : Pt3}
    (h : Interior S p) : Interior T p :=
  let ⟨r, hr, hb⟩ := h; ⟨r, hr, fun q hq => hsub q (hb q hq)⟩

private theorem at_closure_mono {S T : Set3} (hsub : ∀ p, S p → T p) {p : Pt3}
    (h : Closure S p) : Closure T p :=
  fun r hr => let ⟨q, hq, hSq⟩ := h r hr; ⟨q, hq, hsub q hSq⟩

private theorem at_isClosed3_closure (S : Set3) : IsClosed3 (Closure S) := fun _ hp _ hr =>
  let hr2 := at_half_pos hr; let ⟨_, hq, hCq⟩ := hp _ hr2; let ⟨z, hz, hSz⟩ := hCq _ hr2
  ⟨z, at_ball_triangle_half hr hq hz, hSz⟩

private theorem at_interior_idemp {S : Set3} {p : Pt3} (h : Interior S p) :
    Interior (Interior S) p :=
  let ⟨r, hr, hb⟩ := h
  ⟨r, hr, fun _ hq => let ⟨δ, hδ, hs⟩ := at_ball_sub_ball hr hq
    ⟨δ, hδ, fun z hz => hb z (hs z hz)⟩⟩

private theorem at_isRegularClosed_regularize (S : Set3) : IsRegularClosed (Regularize S) :=
  fun p => ⟨fun hp => at_closure_mono (fun _ hq =>
      at_interior_mono (fun _ hz => at_subset_closure hz) (at_interior_idemp hq)) hp,
    fun hp => at_isClosed3_closure (Interior S) p
      (at_closure_mono (fun _ => at_interior_subset) hp)⟩

private theorem at_dense_agreement_imp {S T K : Set3}
    (hS : IsRegularClosed S) (hT : IsRegularClosed T)
    (hKclosed : IsClosed3 K) (hKemp : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3, ¬ K p → S p → T p) : ∀ p : Pt3, S p → T p := by
  intro p hSp; apply (hT p).mpr; intro r hr; have hr2 := at_half_pos hr
  obtain ⟨q, hpq, r1, hr1, hBallS⟩ := ((hS p).mp hSp) (r / (2 : CReal)) hr2
  obtain ⟨ρ, hρpos, hρ_le_r2, hρ_le_r1⟩ := at_exists_min_pos hr2 hr1
  have hex_z : ∃ z : Pt3, Ball q ρ z ∧ ¬ K z := Classical.byContradiction fun hall =>
    hKemp q ⟨ρ, hρpos, fun z hz => Classical.byContradiction fun hnKz => hall ⟨z, hz, hnKz⟩⟩
  obtain ⟨z, hqz, hnKz⟩ := hex_z
  obtain ⟨δ1, hδ1pos, hδ1sub⟩ := at_ball_sub_ball hρpos hqz
  obtain ⟨δ2, hδ2pos, hδ2out⟩ := at_not_closure_iff.mp (fun hcl => hnKz (hKclosed z hcl))
  obtain ⟨δ, hδpos, hδ_le1, hδ_le2⟩ := at_exists_min_pos hδ1pos hδ2pos
  refine ⟨z, at_ball_triangle_half hr hpq (at_ball_mono hρpos.1 hρ_le_r2 hqz), δ, hδpos,
    fun w hzw => hAgree w (hδ2out w (at_ball_mono hδpos.1 hδ_le2 hzw))
      (hBallS w (at_ball_mono hρpos.1 hρ_le_r1 (hδ1sub w (at_ball_mono hδpos.1 hδ_le1 hzw))))⟩

private theorem at_dense_agreement_uniqueness {S T K : Set3}
    (hS : IsRegularClosed S) (hT : IsRegularClosed T)
    (hKclosed : IsClosed3 K) (hKemp : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3, ¬ K p → (S p ↔ T p)) :
    SetEq3 S T := fun p =>
  ⟨at_dense_agreement_imp hS hT hKclosed hKemp (fun q hq h => (hAgree q hq).mp h) p,
   at_dense_agreement_imp hT hS hKclosed hKemp (fun q hq h => (hAgree q hq).mpr h) p⟩

/-! ## 1. Arbitrary-Order (`K ≤ 8`) Contact-Jet Strict Total Order -/

private theorem at_int_mul_bound_20 {a b : Int}
    (ha : atotalCoordBounded a) (hb : atotalCoordBounded b) :
    -(atotalMaxCoord * atotalMaxCoord) ≤ a * b ∧ a * b ≤ atotalMaxCoord * atotalMaxCoord := by
  unfold atotalCoordBounded at ha hb; unfold atotalMaxCoord at ha hb ⊢
  have := Int.mul_nonneg (by omega : (0 : Int) ≤ 1048576 - a) (by omega : (0 : Int) ≤ 1048576 - b)
  have := Int.mul_nonneg (by omega : (0 : Int) ≤ 1048576 + a) (by omega : (0 : Int) ≤ 1048576 + b)
  have := Int.mul_nonneg (by omega : (0 : Int) ≤ 1048576 - a) (by omega : (0 : Int) ≤ 1048576 + b)
  have := Int.mul_nonneg (by omega : (0 : Int) ≤ 1048576 + a) (by omega : (0 : Int) ≤ 1048576 - b)
  grind

/-- Overflow-free `i64` cross-product bound: `|tx|, |ty| ≤ 2^20 → |cross| ≤ 2^41 << 2^63`. -/
public theorem atotalJetLt_cross_in_i64 {a b : AtotalJetSectorModel}
    (ha : atotalJetValid a) (hb : atotalJetValid b) :
    atotalInI64Range (a.tx * b.ty - a.ty * b.tx) := by
  have h1 := at_int_mul_bound_20 ha.2.2.2.1 hb.2.2.2.2.1
  have h2 := at_int_mul_bound_20 ha.2.2.2.2.1 hb.2.2.2.1
  unfold atotalInI64Range
  unfold atotalMaxCoord at h1 h2
  omega

private theorem atotalJetVecLtFrom_irrefl (a : List Int) :
    ∀ k rem : Nat, atotalJetVecLtFrom a a k rem = false
  | _, 0 => rfl
  | k, rem + 1 => by
      simp only [atotalJetVecLtFrom, Int.lt_irrefl, ↓reduceIte]
      exact atotalJetVecLtFrom_irrefl a (k + 1) rem

private theorem atotalJetVecLtFrom_asymm (a b : List Int) :
    ∀ k rem : Nat, atotalJetVecLtFrom a b k rem = true →
      atotalJetVecLtFrom b a k rem = false
  | _, 0, h => by simp [atotalJetVecLtFrom] at h
  | k, rem + 1, h => by
      unfold atotalJetVecLtFrom at h ⊢
      dsimp only at h ⊢
      by_cases h1 : a.getD k 0 < b.getD k 0
      · have h2 : ¬ b.getD k 0 < a.getD k 0 := by omega
        simp only [h1, h2, ↓reduceIte]
      · by_cases h2 : b.getD k 0 < a.getD k 0
        · simp only [h1, h2, ↓reduceIte] at h; cases h
        · simp only [h1, h2, ↓reduceIte] at h ⊢
          exact atotalJetVecLtFrom_asymm a b (k + 1) rem h

private theorem atotalJetVecLtFrom_trans (a b c : List Int) :
    ∀ k rem : Nat, atotalJetVecLtFrom a b k rem = true →
      atotalJetVecLtFrom b c k rem = true →
      atotalJetVecLtFrom a c k rem = true
  | _, 0, h1, _ => by simp [atotalJetVecLtFrom] at h1
  | k, rem + 1, h1, h2 => by
      unfold atotalJetVecLtFrom at h1 h2 ⊢
      dsimp only at h1 h2 ⊢
      by_cases hab : a.getD k 0 < b.getD k 0
      · by_cases hbc : b.getD k 0 < c.getD k 0
        · have hac : a.getD k 0 < c.getD k 0 := by omega
          simp only [hac, ↓reduceIte]
        · by_cases hcb : c.getD k 0 < b.getD k 0
          · simp only [hbc, hcb, ↓reduceIte] at h2; cases h2
          · have hac : a.getD k 0 < c.getD k 0 := by omega
            simp only [hac, ↓reduceIte]
      · by_cases hba : b.getD k 0 < a.getD k 0
        · simp only [hab, hba, ↓reduceIte] at h1; cases h1
        · have heqAB : a.getD k 0 = b.getD k 0 := by omega
          simp only [hab, hba, ↓reduceIte] at h1
          by_cases hbc : b.getD k 0 < c.getD k 0
          · have hac : a.getD k 0 < c.getD k 0 := by omega
            simp only [hac, ↓reduceIte]
          · by_cases hcb : c.getD k 0 < b.getD k 0
            · simp only [hbc, hcb, ↓reduceIte] at h2; cases h2
            · have heqAC : a.getD k 0 = c.getD k 0 := by omega
              simp only [hbc, hcb, ↓reduceIte] at h2
              have h1' : ¬ a.getD k 0 < c.getD k 0 := by omega
              have h2' : ¬ c.getD k 0 < a.getD k 0 := by omega
              simp only [h1', h2', ↓reduceIte]
              exact atotalJetVecLtFrom_trans a b c (k + 1) rem h1 h2

private theorem atotalJetVecLtFrom_total (a b : List Int) :
    ∀ k rem : Nat,
      atotalJetVecLtFrom a b k rem = true ∨
      atotalJetVecLtFrom b a k rem = true ∨
      (∀ j : Nat, k ≤ j → j < k + rem → a.getD j 0 = b.getD j 0)
  | _, 0 => Or.inr (Or.inr fun _ h1 h2 => by omega)
  | k, rem + 1 => by
      by_cases h1 : a.getD k 0 < b.getD k 0
      · exact Or.inl (by unfold atotalJetVecLtFrom; dsimp only; simp only [h1, ↓reduceIte])
      · by_cases h2 : b.getD k 0 < a.getD k 0
        · exact Or.inr (Or.inl (by
            unfold atotalJetVecLtFrom; dsimp only; simp only [h2, ↓reduceIte]))
        · have heq : a.getD k 0 = b.getD k 0 := by omega
          rcases atotalJetVecLtFrom_total a b (k + 1) rem with hlt | hgt | hall
          · exact Or.inl (by
              unfold atotalJetVecLtFrom; dsimp only; simp only [h1, h2, ↓reduceIte]; exact hlt)
          · exact Or.inr (Or.inl (by
              unfold atotalJetVecLtFrom; dsimp only; simp only [h1, h2, ↓reduceIte]; exact hgt))
          · refine Or.inr (Or.inr fun j hj1 hj2 => ?_)
            by_cases hjk : j = k
            · subst hjk; exact heq
            · exact hall j (by omega) (by omega)

private theorem atotalJetVecLtFrom_eq_false_of_all_eq (a b : List Int) :
    ∀ k rem : Nat, (∀ j : Nat, k ≤ j → j < k + rem → a.getD j 0 = b.getD j 0) →
      atotalJetVecLtFrom a b k rem = false
  | _, 0, _ => rfl
  | k, rem + 1, hall => by
      have hk := hall k (by omega) (by omega)
      unfold atotalJetVecLtFrom; dsimp only
      simp only [hk, Int.lt_irrefl, ↓reduceIte]
      exact atotalJetVecLtFrom_eq_false_of_all_eq a b (k + 1) rem
        (fun j hj1 hj2 => hall j (by omega) (by omega))

private theorem at_plucker_cross_trans {ax ay bx by_ cx cy : Int}
    (ha : ax ≠ 0 ∨ ay ≠ 0) (hb : bx ≠ 0 ∨ by_ ≠ 0) (hc : cx ≠ 0 ∨ cy ≠ 0)
    (h1 : atotalHalfPlane ax ay = atotalHalfPlane bx by_)
    (h2 : atotalHalfPlane bx by_ = atotalHalfPlane cx cy)
    (hab : 0 ≤ ax * by_ - ay * bx)
    (hbc : 0 ≤ bx * cy - by_ * cx) :
    0 ≤ ax * cy - ay * cx ∧
    (ax * cy - ay * cx = 0 → ax * by_ - ay * bx = 0 ∧ bx * cy - by_ * cx = 0) := by
  have hidY : by_ * (ax * cy - ay * cx) =
      ay * (bx * cy - by_ * cx) + cy * (ax * by_ - ay * bx) := by grind
  unfold atotalHalfPlane at h1 h2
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
      have hnonneg : 0 ≤ ax * cy - ay * cx := by
        apply Classical.byContradiction; intro hneg
        have : 0 < by_ * (-(ax * cy - ay * cx)) := Int.mul_pos hby (by omega)
        grind
      refine ⟨hnonneg, fun hz => ?_⟩
      rw [hz] at hidY
      have h1z : ay * (bx * cy - by_ * cx) = 0 := by omega
      have h2z : cy * (ax * by_ - ay * bx) = 0 := by omega
      have hbc0 : bx * cy - by_ * cx = 0 := by
        rcases h0a with hayPos | ⟨rfl, _⟩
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
        have : 0 < ay * bx := Int.mul_pos (by omega) hbx; grind
      subst hay0
      have haxPos : 0 < ax := by rcases h0a with h | ⟨_, h⟩ <;> omega
      have hnonneg : 0 ≤ ax * cy - 0 * cx := by
        have := Int.mul_nonneg (by omega : 0 ≤ ax) hcy; grind
      refine ⟨hnonneg, fun hz => ?_⟩
      have hcy0 : cy = 0 := by
        have : ax * cy = 0 := by grind
        rcases Int.mul_eq_zero.mp this with h | h <;> omega
      subst hcy0; exact ⟨by grind, by grind⟩
  · have h0b : ¬ (0 < by_ ∨ (by_ = 0 ∧ 0 < bx)) := fun h => by simp [h0a, h] at h1
    have h0c : ¬ (0 < cy ∨ (cy = 0 ∧ 0 < cx)) := fun h => by simp [h0b, h] at h2
    by_cases hby0 : by_ = 0
    · subst hby0
      have hbxNeg : bx < 0 := by rcases hb with h | h <;> omega
      have hay0 : ay = 0 := by
        apply Classical.byContradiction; intro hne
        have : 0 < (-ay) * (-bx) := Int.mul_pos (by omega) (by omega); grind
      subst hay0
      have haxNeg : ax < 0 := by rcases ha with h | h <;> omega
      have hnonneg : 0 ≤ ax * cy - 0 * cx := by
        have := Int.mul_nonneg (by omega : 0 ≤ -ax) (by omega : 0 ≤ -cy); grind
      refine ⟨hnonneg, fun hz => ?_⟩
      have hcy0 : cy = 0 := by
        have : (-ax) * (-cy) = 0 := by grind
        rcases Int.mul_eq_zero.mp this with h | h <;> omega
      subst hcy0; exact ⟨by grind, by grind⟩
    · have hterm1 : 0 ≤ (-ay) * (bx * cy - by_ * cx) := Int.mul_nonneg (by omega) hbc
      have hterm2 : 0 ≤ (-cy) * (ax * by_ - ay * bx) := Int.mul_nonneg (by omega) hab
      have hnegY : (-by_) * (ax * cy - ay * cx) =
          (-ay) * (bx * cy - by_ * cx) + (-cy) * (ax * by_ - ay * bx) := by grind
      have hnonneg : 0 ≤ ax * cy - ay * cx := by
        apply Classical.byContradiction; intro hneg
        have : 0 < (-by_) * (-(ax * cy - ay * cx)) := Int.mul_pos (by omega) (by omega); grind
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
          have : 0 < (-by_) * (-cx) := Int.mul_pos (by omega) (by omega); grind
        · rcases Int.mul_eq_zero.mp h1z with h | h
          · omega
          · exact h
      have hab0 : ax * by_ - ay * bx = 0 := by
        by_cases hcy0 : cy = 0
        · subst hcy0
          have hcxNeg : cx < 0 := by rcases hc with h | h <;> omega
          have : 0 < (-by_) * (-cx) := Int.mul_pos (by omega) (by omega); grind
        · rcases Int.mul_eq_zero.mp h2z with h | h
          · omega
          · exact h
      exact ⟨hab0, hbc0⟩

/-- Irreflexivity of arbitrary-order contact-jet comparator `atotalJetLt`. -/
public theorem atotalJetLt_irrefl (a : AtotalJetSectorModel) : ¬ atotalJetLt a a := by
  unfold atotalJetLt atotalJetLtBool
  have hcross : a.tx * a.ty - a.ty * a.tx = 0 := by grind
  simp [hcross, atotalJetVecLtFrom_irrefl]

/-- Asymmetry of arbitrary-order contact-jet comparator `atotalJetLt`. -/
public theorem atotalJetLt_asymm {a b : AtotalJetSectorModel}
    (h : atotalJetLt a b) : ¬ atotalJetLt b a := by
  intro hba
  unfold atotalJetLt atotalJetLtBool at h hba
  dsimp only at h hba
  by_cases hhp : atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty
  · simp only [hhp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h hba
    have hneg : b.tx * a.ty - b.ty * a.tx = -(a.tx * b.ty - a.ty * b.tx) := by grind
    rw [hneg] at hba
    by_cases hp : 0 < a.tx * b.ty - a.ty * b.tx
    · have h1 : ¬ 0 < -(a.tx * b.ty - a.ty * b.tx) := by omega
      have h2 : -(a.tx * b.ty - a.ty * b.tx) < 0 := by omega
      simp only [h1, h2, ↓reduceIte] at hba; cases hba
    · by_cases hn : a.tx * b.ty - a.ty * b.tx < 0
      · simp only [hp, hn, ↓reduceIte] at h; cases h
      · have hz : a.tx * b.ty - a.ty * b.tx = 0 := by omega
        simp only [hz, Int.neg_zero, Int.lt_irrefl, ↓reduceIte] at h hba
        have hf := atotalJetVecLtFrom_asymm a.jetC b.jetC 0 atotalMaxJetOrd h
        rw [hf] at hba; cases hba
  · have h1 : (atotalHalfPlane a.tx a.ty != atotalHalfPlane b.tx b.ty) = true := by
      simp [bne_iff_ne, hhp]
    have h2 : (atotalHalfPlane b.tx b.ty != atotalHalfPlane a.tx a.ty) = true := by
      simp [bne_iff_ne, Ne.symm hhp]
    simp only [h1, h2, ↓reduceIte, decide_eq_true_eq] at h hba; omega

/-- Strict transitivity of arbitrary-order (`K ≤ 8`) contact-jet comparator `atotalJetLt`. -/
public theorem atotalJetLt_trans {a b c : AtotalJetSectorModel}
    (ha : atotalJetValid a) (hb : atotalJetValid b) (hc : atotalJetValid c)
    (hab : atotalJetLt a b) (hbc : atotalJetLt b c) : atotalJetLt a c := by
  unfold atotalJetLt atotalJetLtBool at hab hbc ⊢
  dsimp only at hab hbc ⊢
  have hpA : atotalHalfPlane a.tx a.ty = 0 ∨ atotalHalfPlane a.tx a.ty = 1 := by
    unfold atotalHalfPlane; split <;> simp
  have hpB : atotalHalfPlane b.tx b.ty = 0 ∨ atotalHalfPlane b.tx b.ty = 1 := by
    unfold atotalHalfPlane; split <;> simp
  have hpC : atotalHalfPlane c.tx c.ty = 0 ∨ atotalHalfPlane c.tx c.ty = 1 := by
    unfold atotalHalfPlane; split <;> simp
  by_cases h1 : atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty
  · by_cases h2 : atotalHalfPlane b.tx b.ty = atotalHalfPlane c.tx c.ty
    · simp only [h1, h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hab hbc ⊢
      have hcrAB : 0 ≤ a.tx * b.ty - a.ty * b.tx := by
        by_cases hp : 0 < a.tx * b.ty - a.ty * b.tx
        · omega
        · by_cases hn : a.tx * b.ty - a.ty * b.tx < 0
          · simp only [hp, hn, ↓reduceIte] at hab; cases hab
          · omega
      have hcrBC : 0 ≤ b.tx * c.ty - b.ty * c.tx := by
        by_cases hp : 0 < b.tx * c.ty - b.ty * c.tx
        · omega
        · by_cases hn : b.tx * c.ty - b.ty * c.tx < 0
          · simp only [hp, hn, ↓reduceIte] at hbc; cases hbc
          · omega
      obtain ⟨hcrAC, hzAC⟩ := at_plucker_cross_trans
        ha.2.2.2.2.2.1 hb.2.2.2.2.2.1 hc.2.2.2.2.2.1 h1 h2 hcrAB hcrBC
      by_cases hpAC : 0 < a.tx * c.ty - a.ty * c.tx
      · simp only [hpAC, ↓reduceIte]
      · have hz : a.tx * c.ty - a.ty * c.tx = 0 := by omega
        obtain ⟨hzAB, hzBC⟩ := hzAC hz
        simp only [hzAB, Int.lt_irrefl, ↓reduceIte] at hab
        simp only [hzBC, Int.lt_irrefl, ↓reduceIte] at hbc
        simp only [hz, Int.lt_irrefl, ↓reduceIte]
        exact atotalJetVecLtFrom_trans a.jetC b.jetC c.jetC 0 atotalMaxJetOrd hab hbc
    · have hne2 : (atotalHalfPlane b.tx b.ty != atotalHalfPlane c.tx c.ty) = true := by
        simp [bne_iff_ne, h2]
      simp only [hne2, ↓reduceIte, decide_eq_true_eq] at hbc
      have hne3 : (atotalHalfPlane a.tx a.ty != atotalHalfPlane c.tx c.ty) = true := by
        simp [bne_iff_ne]; omega
      simp [hne3]; omega
  · have hne1 : (atotalHalfPlane a.tx a.ty != atotalHalfPlane b.tx b.ty) = true := by
      simp [bne_iff_ne, h1]
    simp only [hne1, ↓reduceIte, decide_eq_true_eq] at hab
    have ha0 : atotalHalfPlane a.tx a.ty = 0 := by omega
    have hb1 : atotalHalfPlane b.tx b.ty = 1 := by omega
    have hc1 : atotalHalfPlane c.tx c.ty = 1 := by
      rcases hpC with h0 | h1'
      · simp [hb1, h0] at hbc
      · exact h1'
    simp [ha0, hc1]

/-- Strict totality modulo identical order-8 contact jet (`atotalSameJet`). -/
public theorem atotalJetLt_total_or_same_jet (a b : AtotalJetSectorModel) :
    atotalJetLt a b ∨ atotalJetLt b a ∨ atotalSameJet a b := by
  unfold atotalJetLt atotalJetLtBool atotalSameJet
  dsimp only
  by_cases hhp : atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty
  · simp only [hhp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hneg : b.tx * a.ty - b.ty * a.tx = -(a.tx * b.ty - a.ty * b.tx) := by grind
    by_cases hp : 0 < a.tx * b.ty - a.ty * b.tx
    · exact Or.inl (by simp only [hp, ↓reduceIte])
    · by_cases hn : a.tx * b.ty - a.ty * b.tx < 0
      · refine Or.inr (Or.inl ?_)
        rw [hneg]
        have hpos : 0 < -(a.tx * b.ty - a.ty * b.tx) := by omega
        simp only [hpos, ↓reduceIte]
      · have hz : a.tx * b.ty - a.ty * b.tx = 0 := by omega
        simp only [hz, Int.lt_irrefl, ↓reduceIte]
        rw [hneg, hz, Int.neg_zero]; simp only [Int.lt_irrefl, ↓reduceIte]
        rcases atotalJetVecLtFrom_total a.jetC b.jetC 0 atotalMaxJetOrd with h1 | h2 | hall
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨trivial, trivial, fun k hk => hall k (by omega) (by omega)⟩)
  · have hpA : atotalHalfPlane a.tx a.ty = 0 ∨ atotalHalfPlane a.tx a.ty = 1 := by
      unfold atotalHalfPlane; split <;> simp
    have hpB : atotalHalfPlane b.tx b.ty = 0 ∨ atotalHalfPlane b.tx b.ty = 1 := by
      unfold atotalHalfPlane; split <;> simp
    have h1 : (atotalHalfPlane a.tx a.ty != atotalHalfPlane b.tx b.ty) = true := by
      simp [bne_iff_ne, hhp]
    have h2 : (atotalHalfPlane b.tx b.ty != atotalHalfPlane a.tx a.ty) = true := by
      simp [bne_iff_ne, Ne.symm hhp]
    rcases hpA with ha0 | ha1 <;> rcases hpB with hb0 | hb1
    · omega
    · exact Or.inl (by simp [ha0, hb1])
    · exact Or.inr (Or.inl (by simp [ha1, hb0]))
    · omega

/-- Composite strict total order theorem for arbitrary-order contact jets (`jet_ord ≤ 8`). -/
public theorem atotal_jet_lt_strict_order :
    (∀ a, ¬ atotalJetLt a a) ∧
    (∀ a b, atotalJetLt a b → ¬ atotalJetLt b a) ∧
    (∀ a b c, atotalJetValid a → atotalJetValid b → atotalJetValid c →
      atotalJetLt a b → atotalJetLt b c → atotalJetLt a c) ∧
    (∀ a b, atotalJetLt a b ∨ atotalJetLt b a ∨ atotalSameJet a b) :=
  ⟨atotalJetLt_irrefl, fun _ _ => atotalJetLt_asymm,
   fun _ _ _ => atotalJetLt_trans, atotalJetLt_total_or_same_jet⟩

/-- Strict generalization of Phase-5b 2nd-order `QuadricSsi.qssiSectorJetLt`:
embedding with `jetOrd = 1`, `jetC = [kappa, 0, ..., 0]` agrees identically! -/
public theorem atotal_jet_lt_generalizes_qssi (a b : QssiSectorModel) :
    atotalJetLt (atotalJetSectorOfQssi a) (atotalJetSectorOfQssi b) ↔ qssiSectorJetLt a b := by
  unfold atotalJetLt atotalJetLtBool atotalJetSectorOfQssi qssiSectorJetLt
  dsimp only
  have hhpEq : ∀ x y : Int, atotalHalfPlane x y = qssiHalfPlane x y := fun _ _ => rfl
  simp only [hhpEq]
  by_cases hhp : qssiHalfPlane a.tx a.ty = qssiHalfPlane b.tx b.ty
  · simp only [hhp, bne_self_eq_false, Bool.false_eq_true, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases hp : 0 < a.tx * b.ty - a.ty * b.tx
    · have hne : a.tx * b.ty - a.ty * b.tx ≠ 0 := by omega
      simp only [hp, hne, ↓reduceIte]; exact Iff.rfl
    · by_cases hn : a.tx * b.ty - a.ty * b.tx < 0
      · have hne : a.tx * b.ty - a.ty * b.tx ≠ 0 := by omega
        simp only [hp, hn, hne, ↓reduceIte]
        exact ⟨fun h => False.elim (Bool.false_ne_true h), False.elim⟩
      · have hz : a.tx * b.ty - a.ty * b.tx = 0 := by omega
        simp only [hz, Int.lt_irrefl, not_true_eq_false, ↓reduceIte]
        unfold atotalJetVecLtFrom
        dsimp only
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        by_cases hk : a.kappa < b.kappa
        · simp [hk]
        · by_cases hkg : b.kappa < a.kappa
          · simp [hk, hkg]
          · simp [hk, hkg, atotalJetVecLtFrom]
  · have h1 : (qssiHalfPlane a.tx a.ty != qssiHalfPlane b.tx b.ty) = true := by
      simp [bne_iff_ne, hhp]
    simp [h1, hhp]

/-- Higher-order contact-jet separation (`k ∈ 1..7`, i.e., 3rd-order `dκ/ds`, 4th-order torus–sphere
osculation, ..., 9th-order): when tangents and all lower jet orders `j < k` tie and
`jetC_a[k] < jetC_b[k]`, `atotalJetLt a b` holds strictly! -/
public theorem atotal_jet_order_higher_separates {a b : AtotalJetSectorModel} {k : Nat}
    (hk : k < atotalMaxJetOrd)
    (hhp : atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty)
    (hcr : a.tx * b.ty - a.ty * b.tx = 0)
    (htie : ∀ j : Nat, j < k → a.jetC.getD j 0 = b.jetC.getD j 0)
    (hsep : a.jetC.getD k 0 < b.jetC.getD k 0) :
    atotalJetLt a b := by
  unfold atotalJetLt atotalJetLtBool
  dsimp only
  simp only [hhp, bne_self_eq_false, Bool.false_eq_true, hcr, Int.lt_irrefl, ↓reduceIte]
  have aux : ∀ (i rem : Nat), i ≤ k → k < i + rem →
      (∀ j, i ≤ j → j < k → a.jetC.getD j 0 = b.jetC.getD j 0) →
      atotalJetVecLtFrom a.jetC b.jetC i rem = true := by
    intro i rem; induction rem generalizing i with
    | zero => intro _ hlt _; omega
    | succ r ih =>
        intro hle hlt htie'
        unfold atotalJetVecLtFrom; dsimp only
        by_cases hik : i = k
        · subst hik; simp only [hsep, ↓reduceIte]
        · have heq := htie' i (by omega) (by omega)
          simp only [heq, Int.lt_irrefl, ↓reduceIte]
          exact ih (i + 1) (by omega) (by omega) (fun j hj1 hj2 => htie' j (by omega) hj2)
  exact aux 0 atotalMaxJetOrd (by omega) hk (fun j _ hj => htie j hj)

/-! ## 2. In-Place Arbitrary-Order Contact-Jet Sorter Correctness (`atotalSortJetSectors`) -/

private theorem atotalSwapAt_len (xs : List AtotalJetSectorModel) (i j : Nat) :
    (atotalSwapAt xs i j).length = xs.length := by
  unfold atotalSwapAt; simp

private theorem atotalSwapAt_perm {xs : List AtotalJetSectorModel} {i : Nat}
    (hi : i + 1 < xs.length) :
    List.Perm xs (atotalSwapAt xs i (i + 1)) := by
  unfold atotalSwapAt
  have h1 : xs.getD i default = xs[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have h2 : xs.getD (i + 1) default = xs[i + 1]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [h1, h2]
  have hsplit : xs = xs.take i ++ (xs[i]'(by omega) :: xs[i + 1]'hi :: xs.drop (i + 2)) := by
    have hd1 : xs.drop i = xs[i]'(by omega) :: xs.drop (i + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have hd2 : xs.drop (i + 1) = xs[i + 1]'hi :: xs.drop (i + 2) :=
      List.drop_eq_getElem_cons hi
    calc xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
      _ = xs.take i ++ (xs[i]'(by omega) :: xs[i + 1]'hi :: xs.drop (i + 2)) := by
          rw [hd1, hd2]
  have hset : ((xs.set i (xs[i + 1]'hi)).set (i + 1) (xs[i]'(by omega))) =
      xs.take i ++ (xs[i + 1]'hi :: xs[i]'(by omega) :: xs.drop (i + 2)) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      by_cases hklt : k < i
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_append_left (by simp; omega), List.getElem_take]
      · by_cases hkeq : k = i
        · subst hkeq
          rw [List.getElem_set_ne (by omega), List.getElem_set_self,
            List.getElem_append_right (by simp; omega)]
          have hmin : (xs.take k).length = k := List.length_take_of_le (by omega)
          simp [hmin]
        · by_cases hks : k = i + 1
          · subst hks
            rw [List.getElem_set_self, List.getElem_append_right (by simp; omega)]
            have hmin : (xs.take i).length = i := List.length_take_of_le (by omega)
            simp [hmin]
          · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
              List.getElem_append_right (by simp; omega)]
            have hmin : (xs.take i).length = i := List.length_take_of_le (by omega)
            have hsub : k - (xs.take i).length = (k - i - 2) + 2 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
            congr 1; omega
  rw [hset]
  have hperm := List.Perm.append_left (xs.take i)
    (List.Perm.swap (xs[i + 1]'hi) (xs[i]'(by omega)) (xs.drop (i + 2)))
  rwa [← hsplit] at hperm

private theorem atotalSwapAt_get {xs : List AtotalJetSectorModel} {i k : Nat}
    (hi : i + 1 < xs.length) (hk : k < (atotalSwapAt xs i (i + 1)).length) :
    (atotalSwapAt xs i (i + 1))[k]'hk =
      if k = i then xs[i + 1]'hi
      else if k = i + 1 then xs[i]'(by omega)
      else xs[k]'(by rw [atotalSwapAt_len] at hk; exact hk) := by
  have hk' : k < xs.length := by rw [atotalSwapAt_len] at hk; exact hk
  unfold atotalSwapAt
  have h1 : xs.getD i default = xs[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have h2 : xs.getD (i + 1) default = xs[i + 1]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  simp only [h1, h2]
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte]
    rw [List.getElem_set_ne (by omega), List.getElem_set_self]
  · by_cases hks : k = i + 1
    · subst hks
      simp only [hki, ↓reduceIte]
      rw [List.getElem_set_self]
    · simp only [hki, hks, ↓reduceIte]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]

private theorem atotalAllValid_of_perm {xs ys : List AtotalJetSectorModel}
    (hp : List.Perm xs ys) (hval : ∀ i (hi : i < xs.length), atotalJetValid (xs[i]'hi)) :
    ∀ i (hi : i < ys.length), atotalJetValid (ys[i]'hi) := by
  intro i hi
  have hmem : ys[i]'hi ∈ xs := hp.symm.subset (List.getElem_mem hi)
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
  rw [← heq]; exact hval j hj

private theorem atotalDistinct_of_perm {xs ys : List AtotalJetSectorModel}
    (hp : List.Perm xs ys) (hdist : AtotalJetsDistinct xs) :
    AtotalJetsDistinct ys := by
  -- Prove by induction on List.Perm!
  have hsym : ∀ a b, atotalSameJet a b → atotalSameJet b a := by
    intro a b ⟨hhp, hcr, hv⟩
    exact ⟨hhp.symm, by grind, fun k hk => (hv k hk).symm⟩
  have hpair : List.Pairwise (fun a b => ¬ atotalSameJet a b) xs :=
    List.pairwise_iff_getElem.mpr hdist
  have hpairY : List.Pairwise (fun a b => ¬ atotalSameJet a b) ys :=
    (hp.pairwise_iff (fun {a b} h hba => h (hsym b a hba))).mp hpair
  exact List.pairwise_iff_getElem.mp hpairY

private theorem atotalInsertDown_spec (xs : List AtotalJetSectorModel) (bound j : Nat)
    (hjb : j ≤ bound) (hb : bound < xs.length)
    (hval : ∀ i (hi : i < xs.length), atotalJetValid (xs[i]'hi))
    (hpre : ∀ a b (ha : a < xs.length) (hb' : b < xs.length),
      a < b → b ≤ bound → a ≠ j → b ≠ j → atotalJetLt (xs[a]'ha) (xs[b]'hb'))
    (hright : ∀ b (hb' : b < xs.length), j < b → b ≤ bound →
      atotalJetLt (xs[j]'(by omega)) (xs[b]'hb')) :
    (∀ out, atotalInsertDown xs j = some out →
      List.Perm xs out ∧ out.length = xs.length ∧
      (∀ a b (ha : a < out.length) (hb' : b < out.length),
        a < b → b ≤ bound → atotalJetLt (out[a]'ha) (out[b]'hb')) ∧
      (∀ k (hk1 : k < xs.length) (hk2 : k < out.length),
        bound < k → out[k]'hk2 = xs[k]'hk1)) ∧
    (AtotalJetsDistinct xs → (atotalInsertDown xs j).isSome) := by
  induction j generalizing xs with
  | zero =>
      constructor
      · intro out hout
        simp only [atotalInsertDown, Option.some.injEq] at hout
        subst hout
        refine ⟨List.Perm.refl _, rfl, ?_, fun _ _ _ _ => rfl⟩
        intro a b ha hb' hab hbb
        by_cases ha0 : a = 0
        · subst ha0; exact hright b hb' (by omega) hbb
        · exact hpre a b ha hb' hab hbb ha0 (by omega)
      · intro _; simp [atotalInsertDown]
  | succ j' ih =>
      have hj1 : j' + 1 < xs.length := by omega
      have hprvD : xs.getD j' default = xs[j']'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hcurD : xs.getD (j' + 1) default = xs[j' + 1]'hj1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]; rfl
      unfold atotalInsertDown
      simp only [hprvD, hcurD]
      by_cases hlt : atotalJetLtBool (xs[j']'(by omega)) (xs[j' + 1]'hj1) = true
      · simp only [hlt, ↓reduceIte]
        constructor
        · intro out hout; injection hout with hout; subst hout
          refine ⟨List.Perm.refl _, rfl, ?_, fun _ _ _ _ => rfl⟩
          intro a b ha hb' hab hbb
          by_cases ha_eq : a = j' + 1
          · subst ha_eq; exact hright b hb' hab hbb
          · by_cases hb_eq : b = j' + 1
            · subst hb_eq
              by_cases ha_j : a = j'
              · subst ha_j; exact hlt
              · exact atotalJetLt_trans (hval a ha) (hval j' (by omega)) (hval (j' + 1) hj1)
                  (hpre a j' ha (by omega) (by omega) (by omega) (by omega) (by omega)) hlt
            · exact hpre a b ha hb' hab hbb ha_eq hb_eq
        · intro _; simp
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        by_cases hgt : atotalJetLtBool (xs[j' + 1]'hj1) (xs[j']'(by omega)) = true
        · simp only [hgt, ↓reduceIte]
          let xs' := atotalSwapAt xs j' (j' + 1)
          have hlen' : xs'.length = xs.length := atotalSwapAt_len xs j' (j' + 1)
          have hperm1 : List.Perm xs xs' := atotalSwapAt_perm hj1
          have hval' := atotalAllValid_of_perm hperm1 hval
          have hpre' : ∀ a b (ha : a < xs'.length) (hb' : b < xs'.length),
              a < b → b ≤ bound → a ≠ j' → b ≠ j' → atotalJetLt (xs'[a]'ha) (xs'[b]'hb') := by
            intro a b ha hb' hab hbb hane hbne
            rw [atotalSwapAt_get hj1 ha, atotalSwapAt_get hj1 hb']
            simp only [hane, hbne, ↓reduceIte]
            by_cases ha1 : a = j' + 1
            · subst ha1
              have hne : b ≠ j' + 1 := by omega
              simp only [hne, ↓reduceIte]
              exact hpre j' b (by omega) (by omega) (by omega) hbb (by omega) hne
            · by_cases hb1 : b = j' + 1
              · subst hb1
                simp only [ha1, ↓reduceIte]
                exact hpre a j' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              · simp only [ha1, hb1, ↓reduceIte]
                exact hpre a b (by omega) (by omega) hab hbb ha1 hb1
          have hright' : ∀ b (hb' : b < xs'.length), j' < b → b ≤ bound →
              atotalJetLt (xs'[j']'(by omega)) (xs'[b]'hb') := by
            intro b hb' hjb' hbb
            have hj'Lt : j' < xs'.length := by omega
            rw [atotalSwapAt_get hj1 hj'Lt, atotalSwapAt_get hj1 hb']
            simp only [↓reduceIte]
            have hne : b ≠ j' := by omega
            simp only [hne, ↓reduceIte]
            by_cases hb1 : b = j' + 1
            · subst hb1; simp only [↓reduceIte]; exact hgt
            · simp only [hb1, ↓reduceIte]; exact hright b (by omega) (by omega) hbb
          obtain ⟨hSound, hTot⟩ := ih xs' (by omega) (by omega) hval' hpre' hright'
          constructor
          · intro out hout
            obtain ⟨hp2, hl2, hs2, htail2⟩ := hSound out hout
            refine ⟨hperm1.trans hp2, hl2.trans hlen', hs2, ?_⟩
            intro k hk1 hk2 hkb
            have hk' : k < xs'.length := by omega
            rw [htail2 k hk' hk2 hkb, atotalSwapAt_get hj1 hk']
            have hn1 : k ≠ j' := by omega
            have hn2 : k ≠ j' + 1 := by omega
            simp [hn1, hn2]
          · intro hdist
            exact hTot (atotalDistinct_of_perm hperm1 hdist)
        · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro _ h; cases h
          · intro hdist
            rcases atotalJetLt_total_or_same_jet (xs[j']'(by omega)) (xs[j' + 1]'hj1) with
              h1 | h2 | hsame
            · exact absurd h1 hlt
            · exact absurd h2 hgt
            · exact False.elim (hdist j' (j' + 1) (by omega) hj1 (by omega) hsame)

private theorem atotalInsertLoop_spec (xs : List AtotalJetSectorModel) (i rem : Nat)
    (hi : 1 ≤ i) (hsum : i + rem = xs.length)
    (hval : ∀ k (hk : k < xs.length), atotalJetValid (xs[k]'hk))
    (hsorted : ∀ a b (ha : a < xs.length) (hb : b < xs.length),
      a < b → b < i → atotalJetLt (xs[a]'ha) (xs[b]'hb)) :
    (∀ out, atotalInsertLoop xs i rem = some out →
      List.Perm xs out ∧ out.length = xs.length ∧ AtotalStrictlySorted out) ∧
    (AtotalJetsDistinct xs → (atotalInsertLoop xs i rem).isSome) := by
  induction rem generalizing xs i with
  | zero =>
      constructor
      · intro out hout
        simp only [atotalInsertLoop, Option.some.injEq] at hout; subst hout
        exact ⟨List.Perm.refl _, rfl, fun a b ha hb hab => hsorted a b ha hb hab (by omega)⟩
      · intro _; simp [atotalInsertLoop]
  | succ r ih =>
      unfold atotalInsertLoop
      have hpre : ∀ a b (ha : a < xs.length) (hb : b < xs.length),
          a < b → b ≤ i → a ≠ i → b ≠ i → atotalJetLt (xs[a]'ha) (xs[b]'hb) :=
        fun a b ha hb hab hbi _ hbne => hsorted a b ha hb hab (by omega)
      have hright : ∀ b (hb : b < xs.length), i < b → b ≤ i →
          atotalJetLt (xs[i]'(by omega)) (xs[b]'hb) := fun _ _ h1 h2 => by omega
      obtain ⟨hDownS, hDownT⟩ := atotalInsertDown_spec xs i i (by omega) (by omega) hval hpre hright
      cases hstep : atotalInsertDown xs i with
      | none =>
          constructor
          · intro _ h; cases h
          · intro hdist
            have hsome := hDownT hdist
            rw [hstep] at hsome; cases hsome
      | some xs' =>
          obtain ⟨hp1, hl1, hs1, _⟩ := hDownS xs' hstep
          have hval' := atotalAllValid_of_perm hp1 hval
          obtain ⟨hLoopS, hLoopT⟩ := ih xs' (i + 1) (by omega) (by omega) hval'
            (fun a b ha hb hab hbi => hs1 a b ha hb hab (by omega))
          constructor
          · intro out hout
            obtain ⟨hp2, hl2, hs2⟩ := hLoopS out hout
            exact ⟨hp1.trans hp2, hl2.trans hl1, hs2⟩
          · intro hdist
            exact hLoopT (atotalDistinct_of_perm hp1 hdist)

/-- **Sorter Soundness**: `atotalSortJetSectors` ALWAYS produces a permutation strictly ordered
under arbitrary-order `atotalJetLt`! -/
public theorem atotal_sort_jet_sectors_sorted_perm {sectors out : List AtotalJetSectorModel}
    (hval : ∀ i (hi : i < sectors.length), atotalJetValid (sectors[i]'hi))
    (hsort : atotalSortJetSectors sectors = some out) :
    List.Perm sectors out ∧ out.length = sectors.length ∧ AtotalStrictlySorted out := by
  unfold atotalSortJetSectors at hsort
  by_cases hlen : sectors.length < 2 ∨ sectors.length > atotalMaxSectors
  · have hb : (decide (sectors.length < 2) || decide (sectors.length > atotalMaxSectors)) = true :=
      Bool.or_eq_true_iff.mpr (hlen.imp decide_eq_true decide_eq_true)
    simp [hb] at hsort
  · have hb : (decide (sectors.length < 2) ||
        decide (sectors.length > atotalMaxSectors)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsort
    exact (atotalInsertLoop_spec sectors 1 (sectors.length - 1) (by omega) (by omega) hval
      (fun _ _ _ _ h1 h2 => by omega)).1 out hsort

/-- **Sorter Totality**: For ANY `2 ≤ n ≤ 16384` valid sectors with pairwise distinct contact jets,
`atotalSortJetSectors` ALWAYS succeeds (`some out`), producing a strictly ordered permutation! -/
public theorem atotal_sort_jet_sectors_total {sectors : List AtotalJetSectorModel}
    (hlo : 2 ≤ sectors.length) (hhi : sectors.length ≤ atotalMaxSectors)
    (hval : ∀ i (hi : i < sectors.length), atotalJetValid (sectors[i]'hi))
    (hdist : AtotalJetsDistinct sectors) :
    ∃ out, atotalSortJetSectors sectors = some out ∧
      List.Perm sectors out ∧ out.length = sectors.length ∧ AtotalStrictlySorted out := by
  have hb : (decide (sectors.length < 2) ||
      decide (sectors.length > atotalMaxSectors)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hsome : (atotalInsertLoop sectors 1 (sectors.length - 1)).isSome :=
    (atotalInsertLoop_spec sectors 1 (sectors.length - 1) (by omega) (by omega) hval
      (fun _ _ _ _ h1 h2 => by omega)).2 hdist
  cases hres : atotalInsertLoop sectors 1 (sectors.length - 1) with
  | none => rw [hres] at hsome; cases hsome
  | some out =>
      have hsort : atotalSortJetSectors sectors = some out := by
        unfold atotalSortJetSectors; simp [hb, hres]
      obtain ⟨hp, hl, hs⟩ := atotal_sort_jet_sectors_sorted_perm hval hsort
      exact ⟨out, hsort, hp, hl, hs⟩

/-! ## 3. Exact 3D Collins CAD Requicha Regularization over `Set3` (`CReal³`) -/

private theorem atotalPropAdjStep_len (cells : List AtotalCadCell3Model) (ad : AtotalCadAdjModel) :
    (atotalPropAdjStep cells ad).length = cells.length := by
  unfold atotalPropAdjStep; split <;> simp

public theorem atotalPropagateClosure_len (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) :
    (atotalPropagateClosure cells adjs).length = cells.length := by
  unfold atotalPropagateClosure
  induction adjs generalizing cells with
  | nil => rfl
  | cons ad rest ih =>
      simp only [List.foldl_cons]; rw [ih, atotalPropAdjStep_len]

public theorem atotalRegularizeBool3D_len (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (adjs : List AtotalCadAdjModel) (op : Nat) :
    (atotalRegularizeBool3D base cells adjs op).length = cells.length := by
  unfold atotalRegularizeBool3D atotalClassifyOpenCells
  rw [atotalPropagateClosure_len, List.length_map]

private theorem list_getElem_eq_of_eq {α : Type} {l1 l2 : List α} {i : Nat}
    (heq : l1 = l2) (h1 : i < l1.length) (h2 : i < l2.length) :
    l1[i]'h1 = l2[i]'h2 := by
  subst heq; rfl

private theorem atotalPropAdjStep_get (cells : List AtotalCadCell3Model) (ad : AtotalCadAdjModel)
    (c : Nat) (hc : c < cells.length) (hc' : c < (atotalPropAdjStep cells ad).length) :
    (atotalPropAdjStep cells ad)[c]'hc' =
      if (cells.getD ad.openCell default).keep3d ≠ 0 ∧ ad.lowCell = c then
        { cells[c]'hc with inClosure := 1 }
      else cells[c]'hc := by
  by_cases hk : (cells.getD ad.openCell default).keep3d ≠ 0
  · have hstep : atotalPropAdjStep cells ad =
        cells.set ad.lowCell { cells.getD ad.lowCell default with inClosure := 1 } := by
      unfold atotalPropAdjStep; dsimp only
      rw [bne_iff_ne.mpr hk]; rfl
    rw [list_getElem_eq_of_eq hstep hc' (by simp; exact hc)]
    by_cases hce : ad.lowCell = c
    · subst hce
      have hd : cells.getD ad.lowCell default = cells[ad.lowCell]'hc := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
      rw [List.getElem_set_self, hd]
      exact (ite_eq_left_iff.mpr fun h => absurd ⟨hk, rfl⟩ h).symm
    · rw [List.getElem_set_ne hce]
      exact (ite_eq_right_iff.mpr fun h => absurd h.2 hce).symm
  · have hk0 : (cells.getD ad.openCell default).keep3d = 0 := by omega
    have hstep : atotalPropAdjStep cells ad = cells := by
      unfold atotalPropAdjStep; dsimp only
      rw [hk0]; rfl
    rw [list_getElem_eq_of_eq hstep hc' hc]
    simp only [hk, false_and, ↓reduceIte]

private theorem atotalPropagateClosure_preserves_fields (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) (c : Nat) (hc : c < cells.length)
    (hc' : c < (atotalPropagateClosure cells adjs).length) :
    let cl0 := cells[c]'hc
    let cl1 := (atotalPropagateClosure cells adjs)[c]'hc'
    cl1.cellId = cl0.cellId ∧ cl1.baseId = cl0.baseId ∧ cl1.stackPos = cl0.stackPos ∧
    cl1.isSection = cl0.isSection ∧ cl1.inA = cl0.inA ∧ cl1.inB = cl0.inB ∧
    cl1.keep3d = cl0.keep3d ∧ cl1.flags = cl0.flags := by
  induction adjs generalizing cells with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons ad rest ih =>
      have hc1 : c < (atotalPropAdjStep cells ad).length := by rw [atotalPropAdjStep_len]; exact hc
      have hc2 : c < (atotalPropagateClosure (atotalPropAdjStep cells ad) rest).length := by
        simpa [atotalPropagateClosure, List.foldl_cons] using hc'
      have h1 := ih (atotalPropAdjStep cells ad) hc1 hc2
      have hg := atotalPropAdjStep_get cells ad c hc hc1
      have hstep :
          let a := (atotalPropAdjStep cells ad)[c]'hc1
          let b := cells[c]'hc
          a.cellId = b.cellId ∧ a.baseId = b.baseId ∧ a.stackPos = b.stackPos ∧
          a.isSection = b.isSection ∧ a.inA = b.inA ∧ a.inB = b.inB ∧
          a.keep3d = b.keep3d ∧ a.flags = b.flags := by
        dsimp only; rw [hg]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨h1.1.trans hstep.1, h1.2.1.trans hstep.2.1, h1.2.2.1.trans hstep.2.2.1,
        h1.2.2.2.1.trans hstep.2.2.2.1, h1.2.2.2.2.1.trans hstep.2.2.2.2.1,
        h1.2.2.2.2.2.1.trans hstep.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans hstep.2.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.2.trans hstep.2.2.2.2.2.2.2⟩

private theorem atotalPropagateClosure_inClosure_iff (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) (c : Nat) (hc : c < cells.length)
    (hc' : c < (atotalPropagateClosure cells adjs).length) :
    ((atotalPropagateClosure cells adjs)[c]'hc').inClosure = 1 ↔
      (cells[c]'hc).inClosure = 1 ∨
      ∃ (a : Nat) (ha : a < adjs.length),
        (adjs[a]'ha).lowCell = c ∧ (cells.getD (adjs[a]'ha).openCell default).keep3d ≠ 0 := by
  induction adjs generalizing cells with
  | nil => simp [atotalPropagateClosure]
  | cons ad rest ih =>
      have hc1 : c < (atotalPropAdjStep cells ad).length := by rw [atotalPropAdjStep_len]; exact hc
      have hc2 : c < (atotalPropagateClosure (atotalPropAdjStep cells ad) rest).length := by
        simpa [atotalPropagateClosure, List.foldl_cons] using hc'
      have hrec := ih (atotalPropAdjStep cells ad) hc1 hc2
      have hKeepStep : ∀ idx, ((atotalPropAdjStep cells ad).getD idx default).keep3d =
          (cells.getD idx default).keep3d := by
        intro idx
        by_cases hi : idx < cells.length
        · have hi' : idx < (atotalPropAdjStep cells ad).length := by
            rw [atotalPropAdjStep_len]; exact hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          dsimp only [Option.getD_some]
          rw [atotalPropAdjStep_get cells ad idx hi hi']; split <;> rfl
        · have hi' : ¬ idx < (atotalPropAdjStep cells ad).length := by
            rw [atotalPropAdjStep_len]; exact hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      have hClosStep : ((atotalPropAdjStep cells ad)[c]'hc1).inClosure = 1 ↔
          (cells[c]'hc).inClosure = 1 ∨
          (ad.lowCell = c ∧ (cells.getD ad.openCell default).keep3d ≠ 0) := by
        rw [atotalPropAdjStep_get cells ad c hc hc1]
        by_cases hboth : (cells.getD ad.openCell default).keep3d ≠ 0 ∧ ad.lowCell = c
        · rw [ite_eq_left_iff.mpr fun h => absurd hboth h]
          exact ⟨fun _ => Or.inr ⟨hboth.2, hboth.1⟩, fun _ => rfl⟩
        · simp only [hboth, ↓reduceIte]
          exact ⟨Or.inl, fun h => h.elim id (fun ⟨h1, h2⟩ => absurd ⟨h2, h1⟩ hboth)⟩
      change ((atotalPropagateClosure (atotalPropAdjStep cells ad) rest)[c]'hc2).inClosure = 1 ↔ _
      rw [hrec]
      constructor
      · rintro (h1 | ⟨a, ha, hlow, hkp⟩)
        · rcases hClosStep.mp h1 with h0 | ⟨hlow, hkp⟩
          · exact Or.inl h0
          · exact Or.inr ⟨0, by simp, hlow, hkp⟩
        · rw [hKeepStep] at hkp
          exact Or.inr ⟨a + 1, by simp; omega, hlow, hkp⟩
      · rintro (h0 | ⟨a, ha, hlow, hkp⟩)
        · exact Or.inl (hClosStep.mpr (Or.inl h0))
        · cases a with
          | zero => exact Or.inl (hClosStep.mpr (Or.inr ⟨hlow, hkp⟩))
          | succ a' =>
              refine Or.inr ⟨a', by simp at ha; omega, hlow, ?_⟩
              rw [hKeepStep]; exact hkp

private theorem atotalClassifyOpenCells_get (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (op c : Nat) (hc : c < cells.length) :
    (atotalClassifyOpenCells base cells op)[c]'(by simp [atotalClassifyOpenCells]; exact hc) =
      atotalClassifyCell base op (cells[c]'hc) := by
  simp [atotalClassifyOpenCells]

private theorem atotalIsOpen3DCell_regularized (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (adjs : List AtotalCadAdjModel) (op c : Nat) :
    atotalIsOpen3DCell base (atotalRegularizeBool3D base cells adjs op) c ↔
      atotalIsOpen3DCell base cells c := by
  unfold atotalIsOpen3DCell
  have hlen : (atotalRegularizeBool3D base cells adjs op).length = cells.length :=
    atotalRegularizeBool3D_len base cells adjs op
  constructor
  · rintro ⟨hc, hb, hd2, hsec⟩
    have hc0 : c < cells.length := by omega
    have hpr := atotalPropagateClosure_preserves_fields (atotalClassifyOpenCells base cells op) adjs
      c (by simp [atotalClassifyOpenCells]; exact hc0) hc
    have hcl := atotalClassifyOpenCells_get base cells op c hc0
    have hbid : ((atotalRegularizeBool3D base cells adjs op)[c]'hc).baseId =
        (cells[c]'hc0).baseId :=
      hpr.2.1.trans (by rw [hcl]; unfold atotalClassifyCell; dsimp only; split <;> rfl)
    have hsc : ((atotalRegularizeBool3D base cells adjs op)[c]'hc).isSection =
        (cells[c]'hc0).isSection :=
      hpr.2.2.2.1.trans (by rw [hcl]; unfold atotalClassifyCell; dsimp only; split <;> rfl)
    exact ⟨hc0, hbid ▸ hb, by simp only [← hbid]; exact hd2, hsc ▸ hsec⟩
  · rintro ⟨hc0, hb, hd2, hsec⟩
    have hc : c < (atotalRegularizeBool3D base cells adjs op).length := by omega
    have hpr := atotalPropagateClosure_preserves_fields (atotalClassifyOpenCells base cells op) adjs
      c (by simp [atotalClassifyOpenCells]; exact hc0) hc
    have hcl := atotalClassifyOpenCells_get base cells op c hc0
    have hbid : ((atotalRegularizeBool3D base cells adjs op)[c]'hc).baseId =
        (cells[c]'hc0).baseId :=
      hpr.2.1.trans (by rw [hcl]; unfold atotalClassifyCell; dsimp only; split <;> rfl)
    have hsc : ((atotalRegularizeBool3D base cells adjs op)[c]'hc).isSection =
        (cells[c]'hc0).isSection :=
      hpr.2.2.2.1.trans (by rw [hcl]; unfold atotalClassifyCell; dsimp only; split <;> rfl)
    exact ⟨hc, hbid.symm ▸ hb, by simp only [hbid]; exact hd2, hsc.symm ▸ hsec⟩

/-- Exact `keep3d` value on EVERY full-dimensional open 3D cell after `atotalRegularizeBool3D`. -/
public theorem atotal_regularize_open_cell_keep {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {adjs : List AtotalCadAdjModel} {op c : Nat}
    (hc : c < cells.length) (hopen : atotalIsOpen3DCell base cells c) :
    let cells' := atotalRegularizeBool3D base cells adjs op
    (cells'[c]'(by rw [atotalRegularizeBool3D_len]; exact hc)).keep3d =
      atotalBoolOpBit op (cells[c]'hc).inA (cells[c]'hc).inB := by
  have hc' : c < (atotalRegularizeBool3D base cells adjs op).length := by
    rw [atotalRegularizeBool3D_len]; exact hc
  have hpr := atotalPropagateClosure_preserves_fields (atotalClassifyOpenCells base cells op) adjs
    c (by simp [atotalClassifyOpenCells]; exact hc) hc'
  have hcl := atotalClassifyOpenCells_get base cells op c hc
  refine hpr.2.2.2.2.2.2.1.trans ?_
  rw [hcl]
  rcases hopen with ⟨_, hb, hd2, hsec⟩
  unfold atotalClassifyCell; dsimp only
  have hbd : base.getD (cells[c]'hc).baseId default = base[(cells[c]'hc).baseId]'hb := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; rfl
  rw [hbd, hd2, hsec]; rfl

/-- Every lower-dimensional cell (`dim < 3`) has `keep3d = 0` and exact `inClosure` propagation
after `atotalRegularizeBool3D`. -/
public theorem atotal_regularize_low_cell_closure {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {adjs : List AtotalCadAdjModel} {op c : Nat}
    (hc : c < cells.length) (hbid : (cells[c]'hc).baseId < base.length)
    (hlow : ¬ atotalIsOpen3DCell base cells c) :
    let cells' := atotalRegularizeBool3D base cells adjs op
    (cells'[c]'(by rw [atotalRegularizeBool3D_len]; exact hc)).keep3d = 0 ∧
    ((cells'[c]'(by rw [atotalRegularizeBool3D_len]; exact hc)).inClosure = 1 ↔
      ∃ (a : Nat) (ha : a < adjs.length),
        (adjs[a]'ha).lowCell = c ∧
        ((atotalClassifyOpenCells base cells op).getD (adjs[a]'ha).openCell
          default).keep3d ≠ 0) := by
  have hc1 : c < (atotalClassifyOpenCells base cells op).length := by
    simp [atotalClassifyOpenCells]; exact hc
  have hc' : c < (atotalRegularizeBool3D base cells adjs op).length := by
    rw [atotalRegularizeBool3D_len]; exact hc
  have hpr := atotalPropagateClosure_preserves_fields (atotalClassifyOpenCells base cells op)
    adjs c hc1 hc'
  have hcl := atotalClassifyOpenCells_get base cells op c hc
  have hNotOpenCond : ¬ ((base.getD (cells[c]'hc).baseId default).dim2 = 2 ∧
      (cells[c]'hc).isSection = 0) := by
    intro ⟨hd2, hsec⟩
    have hbd : base.getD (cells[c]'hc).baseId default = base[(cells[c]'hc).baseId]'hbid := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbid]; rfl
    rw [hbd] at hd2
    exact hlow ⟨hc, hbid, hd2, hsec⟩
  have hZero : (atotalClassifyCell base op (cells[c]'hc)).keep3d = 0 ∧
      (atotalClassifyCell base op (cells[c]'hc)).inClosure = 0 := by
    unfold atotalClassifyCell; dsimp only
    have hf : ((base.getD (cells[c]'hc).baseId default).dim2 == 2 &&
        (cells[c]'hc).isSection == 0) = false := by
      by_cases h1 : (base.getD (cells[c]'hc).baseId default).dim2 = 2
      · by_cases h2 : (cells[c]'hc).isSection = 0
        · exact absurd ⟨h1, h2⟩ hNotOpenCond
        · rw [h1, beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne.mpr h2]
      · rw [beq_eq_false_iff_ne.mpr h1, Bool.false_and]
    rw [hf]; exact ⟨rfl, rfl⟩
  constructor
  · exact hpr.2.2.2.2.2.2.1.trans (by rw [hcl]; exact hZero.1)
  · have hiff := atotalPropagateClosure_inClosure_iff (atotalClassifyOpenCells base cells op)
      adjs c hc1 hc'
    rw [hcl, hZero.2] at hiff
    exact hiff.trans ⟨fun h => h.elim (fun h0 => by cases h0) id, Or.inr⟩

/-- Unbounded outer top/bottom cylindrical sectors ALWAYS have `keep3d = 0` for all `op ≤ 2`! -/
public theorem atotal_regularize_unbounded_outside {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {adjs : List AtotalCadAdjModel} {op b k : Nat}
    (hwf : AtotalCadWf base cells adjs) (hb : b < base.length)
    (hk : k = 0 ∨ k + 1 = (base[b]'hb).stackLen) :
    let sf := (base[b]'hb).stackFirst
    let hidx : sf + k < (atotalRegularizeBool3D base cells adjs op).length := by
      have hbc := hwf.2.2.2.2.2.1 b hb
      rw [atotalRegularizeBool3D_len]; omega
    ((atotalRegularizeBool3D base cells adjs op)[sf + k]'hidx).keep3d = 0 := by
  have hbc := hwf.2.2.2.2.2.1 b hb
  have hst := hbc.2.2.2.2.2.2.2
  have hkLt : k < (base[b]'hb).stackLen := by rcases hk with rfl | h <;> omega
  have hidx0 : (base[b]'hb).stackFirst + k < cells.length := by omega
  have hidx1 : (base[b]'hb).stackFirst + k <
      (atotalRegularizeBool3D base cells adjs op).length := by
    rw [atotalRegularizeBool3D_len]; exact hidx0
  have hunb := (hst.2.2.2.2 k hkLt hidx0).2.2.2.2.2.2.2.2.2.1 hk
  have hpr := atotalPropagateClosure_preserves_fields (atotalClassifyOpenCells base cells op) adjs
    ((base[b]'hb).stackFirst + k) (by simp [atotalClassifyOpenCells]; exact hidx0) hidx1
  have hcl := atotalClassifyOpenCells_get base cells op ((base[b]'hb).stackFirst + k) hidx0
  refine hpr.2.2.2.2.2.2.1.trans ?_
  rw [hcl]
  unfold atotalClassifyCell; dsimp only
  split
  · simp only [atotalBoolOpBit, hunb.2.2.2.1, hunb.2.2.2.2]
    split <;> simp
  · rfl

private theorem atotalBoolOpBit_iff_raw_ok {op inA inB : Nat} (hinB : inB ≤ 1) :
    atotalBoolOpBit op inA inB = 1 ↔
      (if op = 0 then inA = 1 ∨ inB = 1
       else if op = 1 then inA = 1 ∧ inB = 1
       else inA = 1 ∧ ¬ (inB = 1)) := by
  unfold atotalBoolOpBit
  by_cases h0 : op = 0
  · subst h0; simp only [↓reduceIte]; split <;> simp_all
  · by_cases h1 : op = 1
    · subst h1; simp only [h0, ↓reduceIte]; split <;> simp_all
    · simp only [h0, h1, ↓reduceIte]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hinB with rfl | rfl <;>
        by_cases hia : inA = 1 <;> simp [hia]

private theorem atotalKeptOpenSet3_open {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {A B K : Set3} {cellRegion : Nat → Set3}
    (hsem : AtotalCad3DSemantic base cells A B K cellRegion)
    (cells' : List AtotalCadCell3Model)
    (hopenEq : ∀ c, atotalIsOpen3DCell base cells' c ↔ atotalIsOpen3DCell base cells c)
    {p : Pt3} (hp : atotalKeptOpenSet3 base cells' cellRegion p) :
    Interior (atotalKeptOpenSet3 base cells' cellRegion) p := by
  rcases hp with ⟨c, hc, hopen', hkeep, hreg⟩
  have hopen := (hopenEq c).mp hopen'
  obtain ⟨r, hr, hball⟩ := hsem.cellOpen c hopen p hreg
  exact ⟨r, hr, fun q hq => ⟨c, hc, hopen', hkeep, hball q hq⟩⟩

private theorem atotalKeptSolidSet3_regular {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {A B K : Set3} {cellRegion : Nat → Set3}
    (hsem : AtotalCad3DSemantic base cells A B K cellRegion)
    (cells' : List AtotalCadCell3Model)
    (hopenEq : ∀ c, atotalIsOpen3DCell base cells' c ↔ atotalIsOpen3DCell base cells c) :
    IsRegularClosed (atotalKeptSolidSet3 base cells' cellRegion) := by
  have heq : SetEq3 (atotalKeptOpenSet3 base cells' cellRegion)
      (Interior (atotalKeptOpenSet3 base cells' cellRegion)) := fun p =>
    ⟨atotalKeptOpenSet3_open hsem cells' hopenEq, at_interior_subset⟩
  have hreg : SetEq3 (atotalKeptSolidSet3 base cells' cellRegion)
      (Regularize (atotalKeptOpenSet3 base cells' cellRegion)) := fun p => by
    unfold atotalKeptSolidSet3 Regularize
    constructor
    · exact at_closure_mono (fun q hq => (heq q).mp hq)
    · exact at_closure_mono (fun q hq => (heq q).mpr hq)
  intro p
  have hr := at_isRegularClosed_regularize (atotalKeptOpenSet3 base cells' cellRegion) p
  have hregEq : Regularize (atotalKeptSolidSet3 base cells' cellRegion) p ↔
      Regularize (Regularize (atotalKeptOpenSet3 base cells' cellRegion)) p := by
    unfold Regularize
    constructor
    · exact at_closure_mono (fun _ h => at_interior_mono (fun q hq => (hreg q).mp hq) h)
    · exact at_closure_mono (fun _ h => at_interior_mono (fun q hq => (hreg q).mpr hq) h)
  exact (hreg p).trans (hr.trans hregEq.symm)

private theorem atotal_open_cell_agrees_with_regOp {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {adjs : List AtotalCadAdjModel}
    {A B K : Set3} {cellRegion : Nat → Set3} {op : Nat}
    (hop : op ≤ 2) (hInB : ∀ c (hc : c < cells.length), (cells[c]'hc).inB ≤ 1)
    (hsem : AtotalCad3DSemantic base cells A B K cellRegion) :
    let cells' := atotalRegularizeBool3D base cells adjs op
    ∀ p : Pt3, ¬ K p →
      (atotalKeptSolidSet3 base cells' cellRegion p ↔ RegOp (atotalOpOfNat op) A B p) := by
  intro cells' p hnKp
  obtain ⟨c, hopen, hreg⟩ := hsem.coverOffK p hnKp
  rcases hopen with ⟨hc, hb, hd2, hsec⟩
  have hopenFull : atotalIsOpen3DCell base cells c := ⟨hc, hb, hd2, hsec⟩
  obtain ⟨r, hr, hball⟩ := hsem.cellOpen c hopenFull p hreg
  have hkeepEq : (cells'[c]'(by rw [atotalRegularizeBool3D_len]; exact hc)).keep3d =
      atotalBoolOpBit op (cells[c]'hc).inA (cells[c]'hc).inB :=
    atotal_regularize_open_cell_keep hc hopenFull
  have hcellSign : ∀ q, Ball p r q →
      (A q ↔ (cells[c]'hc).inA = 1) ∧ (B q ↔ (cells[c]'hc).inB = 1) :=
    fun q hq => hsem.signInv c hc hopenFull q (hball q hq)
  have hrawOnBall : ∀ q, Ball p r q →
      ((if op = 0 then A q ∨ B q else if op = 1 then A q ∧ B q else A q ∧ ¬ B q) ↔
        atotalBoolOpBit op (cells[c]'hc).inA (cells[c]'hc).inB = 1) := by
    intro q hq
    obtain ⟨hAq, hBq⟩ := hcellSign q hq
    rw [atotalBoolOpBit_iff_raw_ok (hInB c hc)]
    by_cases h0 : op = 0
    · subst h0; simp [hAq, hBq]
    · by_cases h1 : op = 1
      · subst h1; simp [hAq, hBq]
      · simp [h0, h1, hAq, hBq]
  have hRegOpIff : RegOp (atotalOpOfNat op) A B p ↔
      atotalBoolOpBit op (cells[c]'hc).inA (cells[c]'hc).inB = 1 := by
    have hRawDef : ∀ q, RegOp (atotalOpOfNat op) A B q ↔
        Regularize (fun z =>
          if op = 0 then A z ∨ B z else if op = 1 then A z ∧ B z else A z ∧ ¬ B z) q := by
      intro q
      rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with rfl | rfl | rfl <;>
        simp [RegOp, atotalOpOfNat, RegUnion, RegInter, RegDiff]
    rw [hRawDef p]
    constructor
    · intro hcl
      obtain ⟨q, hq, hint⟩ := hcl r hr
      exact (hrawOnBall q hq).mp (at_interior_subset hint)
    · intro hbit
      exact at_subset_closure ⟨r, hr, fun q hq => (hrawOnBall q hq).mpr hbit⟩
  have hKeptIff : atotalKeptSolidSet3 base cells' cellRegion p ↔
      atotalBoolOpBit op (cells[c]'hc).inA (cells[c]'hc).inB = 1 := by
    constructor
    · intro hcl
      obtain ⟨q, hq, c2, hc2, hopen2', hkeep2, hreg2⟩ := hcl r hr
      have hopen2 := (atotalIsOpen3DCell_regularized base cells adjs op c2).mp hopen2'
      have hce : c2 = c := Classical.byContradiction fun hne =>
        hsem.pairwise c2 c hopen2 hopenFull hne q hreg2 (hball q hq)
      subst hce
      rw [← hkeepEq]; exact hkeep2
    · intro hbit
      have hopen' := (atotalIsOpen3DCell_regularized base cells adjs op c).mpr hopenFull
      exact at_subset_closure ⟨c, by rw [atotalRegularizeBool3D_len]; exact hc, hopen',
        hkeepEq.trans hbit, hreg⟩
  exact hKeptIff.trans hRegOpIff.symm

public theorem atotalCadWf_cell_fields {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {adjs : List AtotalCadAdjModel}
    (hwf : AtotalCadWf base cells adjs) (c : Nat) (hc : c < cells.length) :
    (cells[c]'hc).baseId < base.length ∧ (cells[c]'hc).inA ≤ 1 ∧ (cells[c]'hc).inB ≤ 1 := by
  have hBase := hwf.2.2.2.2.2.1; have hSum := hwf.2.2.2.2.2.2.1
  suffices h : ∀ (n : Nat), n ≤ base.length → c < atotalStackPrefixSum base n →
      (cells[c]'hc).baseId < base.length ∧ (cells[c]'hc).inA ≤ 1 ∧ (cells[c]'hc).inB ≤ 1 from
    h base.length (Nat.le_refl _) (by rw [hSum]; exact hc)
  intro n hn hlt; induction n with
  | zero => simp [atotalStackPrefixSum] at hlt
  | succ m ih =>
      have hm : m < base.length := by omega
      rw [atotalStackPrefixSum, List.getElem?_eq_getElem hm] at hlt; dsimp only at hlt
      by_cases hlt' : c < atotalStackPrefixSum base m
      · exact ih (by omega) hlt'
      · have hbm := hBase m hm; have hst := hbm.2.2.2.2.2.2.2; have hsf := hbm.2.2.2.1
        have hkLt : c - (base[m]'hm).stackFirst < (base[m]'hm).stackLen := by omega
        have hsum : (base[m]'hm).stackFirst + (c - (base[m]'hm).stackFirst) = c := by omega
        have hcl := hst.2.2.2.2 (c - (base[m]'hm).stackFirst) hkLt (by rw [hsum]; exact hc)
        rw [show cells[(base[m]'hm).stackFirst + (c - (base[m]'hm).stackFirst)]'(by
            rw [hsum]; exact hc) = cells[c]'hc by congr 1] at hcl
        refine ⟨by omega, ?_, ?_⟩
        · by_cases hEnd : c - (base[m]'hm).stackFirst = 0 ∨
              c - (base[m]'hm).stackFirst + 1 = (base[m]'hm).stackLen
          · have := hcl.2.2.2.2.2.2.2.2.2.1 hEnd; omega
          · by_cases hs0 : (cells[c]'hc).isSection = 0
            · have h := (hcl.2.2.2.2.2.2.2.2.2.2.1 ⟨by omega, by omega, hs0⟩).2.2.2.1
              by_cases hsa : (cells[c]'hc).sigmaA = -1 <;> simp [hsa] at h <;> omega
            · exact (hcl.2.2.2.2.2.2.2.2.2.2.2 (by have := hcl.2.2.2.1; omega)).2.2.2.1
        · by_cases hEnd : c - (base[m]'hm).stackFirst = 0 ∨
              c - (base[m]'hm).stackFirst + 1 = (base[m]'hm).stackLen
          · have := hcl.2.2.2.2.2.2.2.2.2.1 hEnd; omega
          · by_cases hs0 : (cells[c]'hc).isSection = 0
            · have h := (hcl.2.2.2.2.2.2.2.2.2.2.1 ⟨by omega, by omega, hs0⟩).2.2.2.2
              by_cases hsb : (cells[c]'hc).sigmaB = -1 <;> simp [hsb] at h <;> omega
            · exact (hcl.2.2.2.2.2.2.2.2.2.2.2 (by have := hcl.2.2.2.1; omega)).2.2.2.2

/-- **Exact 3D Collins CAD Requicha Regularization Theorem (`Set3`)**:
For ANY regular-closed analytic solids `A, B` partitioned off their closed empty-interior surface
skeleton `K` by a well-formed sign-invariant 3D Collins CAD cell decomposition:
1. The closure of the kept full-dimensional open 3D cells emitted by `atotalRegularizeBool3D`
   equals **EXACT `RegOp (atotalOpOfNat op) A B`** (`SetEq3`)!
2. Adding or removing ANY lower-dimensional subset `L ⊆ K` (isolated tangency points, 1D tangent
   curves, cusps, zero-thickness membranes) leaves `Regularize` completely invariant!
3. Any point `p` with a neighborhood disjoint from all kept open 3D cells is strictly excluded
   from `RegOp (atotalOpOfNat op) A B`! -/
public theorem atotal_regularize_kills_zero_measure_artifacts
    {base : List AtotalBaseCell2DModel} {cells : List AtotalCadCell3Model}
    {adjs : List AtotalCadAdjModel} {A B K : Set3} {cellRegion : Nat → Set3} {op : Nat}
    (hop : op ≤ 2) (hwf : AtotalCadWf base cells adjs)
    (hsem : AtotalCad3DSemantic base cells A B K cellRegion) :
    let cells' := atotalRegularizeBool3D base cells adjs op
    SetEq3 (atotalKeptSolidSet3 base cells' cellRegion) (RegOp (atotalOpOfNat op) A B) ∧
    (∀ L : Set3, (∀ p, L p → K p) →
      SetEq3 (Regularize (fun p => atotalRawSet3Op op A B p ∨ L p))
             (RegOp (atotalOpOfNat op) A B) ∧
      SetEq3 (Regularize (fun p => atotalRawSet3Op op A B p ∧ ¬ L p))
             (RegOp (atotalOpOfNat op) A B)) ∧
    (∀ p : Pt3,
      (∃ r : CReal, (0 : CReal) < r ∧
        ∀ (c : Nat) (hc : c < cells'.length),
          atotalIsOpen3DCell base cells' c → (cells'[c]'hc).keep3d = 1 →
          SetDisjoint3 (Ball p r) (cellRegion c)) →
      ¬ RegOp (atotalOpOfNat op) A B p) := by
  intro cells'
  have hInB : ∀ c (hc : c < cells.length), (cells[c]'hc).inB ≤ 1 :=
    fun c hc => (atotalCadWf_cell_fields hwf c hc).2.2
  have hRegOpReg : IsRegularClosed (RegOp (atotalOpOfNat op) A B) := by
    rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with rfl | rfl | rfl <;>
      exact at_isRegularClosed_regularize _
  have hMain : SetEq3 (atotalKeptSolidSet3 base cells' cellRegion)
      (RegOp (atotalOpOfNat op) A B) :=
    at_dense_agreement_uniqueness
      (atotalKeptSolidSet3_regular hsem cells' (atotalIsOpen3DCell_regularized base cells adjs op))
      hRegOpReg hsem.closedK hsem.emptyK
      (atotal_open_cell_agrees_with_regOp hop hInB hsem)
  refine ⟨hMain, ?_, ?_⟩
  · intro L hLK
    have hRegRaw : SetEq3 (Regularize (atotalRawSet3Op op A B)) (RegOp (atotalOpOfNat op) A B) := by
      intro p; rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with rfl | rfl | rfl <;>
        simp [RegOp, atotalOpOfNat, RegUnion, RegInter, RegDiff, atotalRawSet3Op]
    have hOffAgree : ∀ (S : Set3), (∀ p, ¬ K p → (S p ↔ atotalRawSet3Op op A B p)) →
        SetEq3 (Regularize S) (RegOp (atotalOpOfNat op) A B) := by
      intro S hS
      apply at_dense_agreement_uniqueness (at_isRegularClosed_regularize S) hRegOpReg
        hsem.closedK hsem.emptyK
      intro p hnKp
      obtain ⟨r, hr, hballK⟩ := at_not_closure_iff.mp (fun hcl => hnKp (hsem.closedK p hcl))
      have hIntEq : ∀ q, Ball p r q → (Interior S q ↔ Interior (atotalRawSet3Op op A B) q) := by
        intro q hq; obtain ⟨δ, hδ, hsub⟩ := at_ball_sub_ball hr hq
        refine ⟨fun ⟨r1, hr1, hb1⟩ => let ⟨ρ, hρ, hρ1, hρ2⟩ := at_exists_min_pos hδ hr1
          ⟨ρ, hρ, fun z hz => (hS z (hballK z (hsub z (at_ball_mono hρ.1 hρ1 hz)))).mp
            (hb1 z (at_ball_mono hρ.1 hρ2 hz))⟩,
          fun ⟨r1, hr1, hb1⟩ => let ⟨ρ, hρ, hρ1, hρ2⟩ := at_exists_min_pos hδ hr1
          ⟨ρ, hρ, fun z hz => (hS z (hballK z (hsub z (at_ball_mono hρ.1 hρ1 hz)))).mpr
            (hb1 z (at_ball_mono hρ.1 hρ2 hz))⟩⟩
      rw [← hRegRaw p]
      exact ⟨fun hcl r1 hr1 => let ⟨ρ, hρ, hρ1, hρ2⟩ := at_exists_min_pos hr hr1
        let ⟨q, hq, hInt⟩ := hcl ρ hρ
        ⟨q, at_ball_mono hρ.1 hρ2 hq, (hIntEq q (at_ball_mono hρ.1 hρ1 hq)).mp hInt⟩,
        fun hcl r1 hr1 => let ⟨ρ, hρ, hρ1, hρ2⟩ := at_exists_min_pos hr hr1
        let ⟨q, hq, hInt⟩ := hcl ρ hρ
        ⟨q, at_ball_mono hρ.1 hρ2 hq, (hIntEq q (at_ball_mono hρ.1 hρ1 hq)).mpr hInt⟩⟩
    exact ⟨hOffAgree _ (fun p hnKp =>
              ⟨fun h => h.elim id (fun hL => absurd (hLK p hL) hnKp), Or.inl⟩),
           hOffAgree _ (fun p hnKp => ⟨And.left, fun h => ⟨h, fun hL => hnKp (hLK p hL)⟩⟩)⟩
  · intro p ⟨r, hr, hdisj⟩ hReg
    obtain ⟨q, hq, c, hc, hopen, hkeep, hreg⟩ := ((hMain p).mpr hReg) r hr
    exact hdisj c hc hopen hkeep q hq hreg

/-! ## 4. 2-Chain Flux Conservation, Even Parity, Pinch Twin Involution, & Triple Vertex Stars -/

private theorem atotalExtractRegBoundaryAux_flux (cells : List AtotalCadCell3Model)
    (fluxFn : Nat → CReal) (hKeep : ∀ c (hc : c < cells.length), (cells[c]'hc).keep3d ≤ 1) :
    ∀ (sheets : List AtotalSheetModel) (outIdx : Nat),
      (∀ sh ∈ sheets, sh.cellBelow < cells.length ∧ sh.cellAbove < cells.length) →
      atotalTotalCellsFlux cells fluxFn sheets =
        atotalTotalBoundaryFlux fluxFn (atotalExtractRegBoundaryAux cells sheets outIdx)
  | [], _, _ => rfl
  | sh :: rest, outIdx, hmem => by
      obtain ⟨hb, ha⟩ := hmem sh (by simp)
      have hrest := atotalExtractRegBoundaryAux_flux cells fluxFn hKeep rest
      have hkb : (cells.getD sh.cellBelow default).keep3d ≤ 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; exact hKeep _ hb
      have hka : (cells.getD sh.cellAbove default).keep3d ≤ 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; exact hKeep _ ha
      simp only [atotalTotalCellsFlux, atotalExtractRegBoundaryAux]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkb with hkb0 | hkb1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hka with hka0 | hka1
      · simp only [hkb0, hka0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [← hrest outIdx (fun s hs => hmem s (List.mem_cons_of_mem _ hs))]
        unfold atotalCellSheetFlux; simp only [hkb0, hka0]; grind
      · simp only [hkb0, hka1, bne_iff_ne, ne_eq, Nat.zero_ne_one, not_false_eq_true, ↓reduceIte,
          Nat.reduceBEq, Bool.false_eq_true, atotalTotalBoundaryFlux]
        rw [← hrest (outIdx + 1) (fun s hs => hmem s (List.mem_cons_of_mem _ hs))]
        unfold atotalCellSheetFlux atotalBndFaceFlux; simp only [hkb0, hka1]; grind
      · simp only [hkb1, hka0, bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte,
          beq_self_eq_true, atotalTotalBoundaryFlux]
        rw [← hrest (outIdx + 1) (fun s hs => hmem s (List.mem_cons_of_mem _ hs))]
        unfold atotalCellSheetFlux atotalBndFaceFlux; simp only [hkb1, hka0]; grind
      · simp only [hkb1, hka1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [← hrest outIdx (fun s hs => hmem s (List.mem_cons_of_mem _ hs))]
        unfold atotalCellSheetFlux; simp only [hkb1, hka1]; grind

/-- **Exact 2-Chain Boundary Flux Conservation & Internal/Osculating Wall Cancellation**:
Internal & osculating walls (`keep_below = keep_above`) contribute `0 : CReal` flux and are dropped
by `atotalExtractRegBoundary`; total 2-chain flux over all kept 3D cells equals total flux over
the extracted oriented boundary faces! -/
public theorem atotal_extract_boundary_flux_cancel {cells : List AtotalCadCell3Model}
    {sheets : List AtotalSheetModel} (hwf : AtotalSheetsWf cells sheets)
    (fluxFn : Nat → CReal) :
    (∀ (s : Nat) (hs : s < sheets.length),
      let sh := sheets[s]'hs
      (cells.getD sh.cellBelow default).keep3d = (cells.getD sh.cellAbove default).keep3d →
      atotalCellSheetFlux cells sh (fluxFn sh.sheetId) = (0 : CReal)) ∧
    atotalTotalCellsFlux cells fluxFn sheets =
      atotalTotalBoundaryFlux fluxFn (atotalExtractRegBoundary cells sheets) := by
  constructor
  · intro s hs; dsimp only; intro heq
    unfold atotalCellSheetFlux; rw [heq]
    by_cases h1 : (cells.getD (sheets[s]'hs).cellAbove default).keep3d = 1 <;>
      simp only [h1, ↓reduceIte] <;> grind
  · exact atotalExtractRegBoundaryAux_flux cells fluxFn hwf.2.2.2.1 sheets 0 (fun sh hmem => by
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hmem
      have hsh := hwf.2.2.2.2 s hs
      exact ⟨hsh.2.2.1, hsh.2.2.2.1⟩)

private theorem atotalExtractRegBoundaryAux_len_le (cells : List AtotalCadCell3Model)
    (sheets : List AtotalSheetModel) (outIdx : Nat) :
    (atotalExtractRegBoundaryAux cells sheets outIdx).length ≤ sheets.length := by
  induction sheets generalizing outIdx with
  | nil => simp [atotalExtractRegBoundaryAux]
  | cons sh rest ih =>
      simp only [atotalExtractRegBoundaryAux, List.length_cons]
      split
      · simp only [List.length_cons]; have := ih (outIdx + 1); omega
      · have := ih outIdx; omega

/-- Length of extracted boundary faces is always bounded by `sheets.length`. -/
public theorem atotalExtractRegBoundary_len_le (cells : List AtotalCadCell3Model)
    (sheets : List AtotalSheetModel) :
    (atotalExtractRegBoundary cells sheets).length ≤ sheets.length :=
  atotalExtractRegBoundaryAux_len_le cells sheets 0

private theorem atotalBranchSurviving_len_le (cells : List AtotalCadCell3Model)
    (sectors : List AtotalJetSectorModel) (sf k : Nat) :
    (atotalBranchSurviving cells sectors sf k).length ≤ k := by
  induction k with
  | zero => simp [atotalBranchSurviving]
  | succ j ih =>
      unfold atotalBranchSurviving; dsimp only
      split
      · simp only [List.length_append, List.length_singleton]; omega
      · omega

private theorem atotalBranchSurviving_parity_alt
    (cells : List AtotalCadCell3Model) (sectors : List AtotalJetSectorModel) (sf sd : Nat)
    (hring : AtotalBranchRingWf cells sectors sf sd) :
    ∀ (k : Nat) (hk1 : 1 ≤ k) (hksd : k ≤ sd),
      let surv := atotalBranchSurviving cells sectors sf k
      let hsf0 : sf < sectors.length :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by have := hring.2.2.1; omega)) hring.2.2.2.1
      let hsk : sf + k - 1 < sectors.length := by
        have := hring.2.2.2.1; omega
      let startKeep := (cells.getD (sectors[sf]'hsf0).cellBelow default).keep3d
      let curKeep := (cells.getD (sectors[sf + k - 1]'hsk).cellAbove default).keep3d
      (surv.length % 2 = if startKeep = curKeep then 0 else 1) ∧
      (∀ (p : Nat) (hp : p < surv.length),
        let (_, _, kb, ka) := surv[p]'hp
        kb ≤ 1 ∧ ka ≤ 1 ∧ kb ≠ ka ∧
        kb = if p % 2 = 0 then startKeep else 1 - startKeep) := by
  intro k hk1 hksd
  have hsd2 := hring.2.2.1
  have hsfsd := hring.2.2.2.1
  induction k with
  | zero => omega
  | succ j ih =>
      have hjIdx : sf + j < sectors.length := by omega
      have hsecJ := hring.2.2.2.2.2.1 j (by omega) hjIdx
      have hsecD : sectors.getD (sf + j) default = sectors[sf + j]'hjIdx := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjIdx]; rfl
      have hkbLe : (cells.getD (sectors[sf + j]'hjIdx).cellBelow default).keep3d ≤ 1 :=
        hsecJ.2.2.2.1
      have hkaLe : (cells.getD (sectors[sf + j]'hjIdx).cellAbove default).keep3d ≤ 1 :=
        hsecJ.2.2.2.2.1
      by_cases hj0 : j = 0
      · subst hj0
        dsimp only
        have hget0 : sectors[sf + 1 - 1]'(by omega) = sectors[sf]'hjIdx := by congr 1
        rw [hget0]
        by_cases hne : (cells.getD (sectors[sf]'hjIdx).cellBelow default).keep3d ≠
            (cells.getD (sectors[sf]'hjIdx).cellAbove default).keep3d
        · have hSurv1 : atotalBranchSurviving cells sectors sf (0 + 1) =
              [(sf, sectors[sf]'hjIdx,
                (cells.getD (sectors[sf]'hjIdx).cellBelow default).keep3d,
                (cells.getD (sectors[sf]'hjIdx).cellAbove default).keep3d)] := by
            change (if (cells.getD (sectors.getD (sf + 0) default).cellBelow default).keep3d !=
                       (cells.getD (sectors.getD (sf + 0) default).cellAbove default).keep3d then
                    [] ++ [(sf + 0, sectors.getD (sf + 0) default,
                      (cells.getD (sectors.getD (sf + 0) default).cellBelow default).keep3d,
                      (cells.getD (sectors.getD (sf + 0) default).cellAbove default).keep3d)]
                    else []) = _
            have hsec0 : sectors.getD (sf + 0) default = sectors[sf]'hjIdx := hsecD
            rw [hsec0, bne_iff_ne.mpr hne]; rfl
          rw [hSurv1]
          refine ⟨by simp only [List.length_singleton, Nat.one_mod, hne, ↓reduceIte],
            fun p hp => ?_⟩
          have hp0 : p = 0 := by simp at hp; omega
          subst hp0
          simp only [List.getElem_cons_zero]
          exact ⟨hkbLe, hkaLe, hne, by simp⟩
        · have heq : (cells.getD (sectors[sf]'hjIdx).cellBelow default).keep3d =
              (cells.getD (sectors[sf]'hjIdx).cellAbove default).keep3d := by omega
          have hSurv1 : atotalBranchSurviving cells sectors sf (0 + 1) = [] := by
            change (if (cells.getD (sectors.getD (sf + 0) default).cellBelow default).keep3d !=
                       (cells.getD (sectors.getD (sf + 0) default).cellAbove default).keep3d then
                    [] ++ [(sf + 0, sectors.getD (sf + 0) default,
                      (cells.getD (sectors.getD (sf + 0) default).cellBelow default).keep3d,
                      (cells.getD (sectors.getD (sf + 0) default).cellAbove default).keep3d)]
                    else []) = _
            have hsec0 : sectors.getD (sf + 0) default = sectors[sf]'hjIdx := hsecD
            rw [hsec0, heq]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rw [hSurv1]
          exact ⟨by simp only [List.length_nil, Nat.zero_mod, heq, ↓reduceIte],
            fun p hp => by simp at hp⟩
      · obtain ⟨hpar, halt⟩ := ih (by omega) (by omega)
        have hprevSec := hring.2.2.2.2.2.1 (j - 1) (by omega) (by omega)
        have hlink : (sectors[sf + (j - 1)]'(by omega)).cellAbove =
            (sectors[sf + j]'hjIdx).cellBelow := by
          have := hprevSec.2.2.2.2.2.2 (by omega) (by omega)
          have heq1 : sf + (j - 1) + 1 = sf + j := by omega
          simpa [heq1] using this.2
        have hlink' : (sectors[sf + j - 1]'(by omega)).cellAbove =
            (sectors[sf + j]'hjIdx).cellBelow := by
          have heq2 : sf + j - 1 = sf + (j - 1) := by omega
          simpa [heq2] using hlink
        have hStartLe : (cells.getD (sectors[sf]'(by omega)).cellBelow default).keep3d ≤ 1 :=
          (hring.2.2.2.2.2.1 0 (by omega) (by omega)).2.2.2.1
        dsimp only at hpar halt ⊢
        rw [hlink'] at hpar
        have hgetJ : sectors[sf + (j + 1) - 1]'(by omega) = sectors[sf + j]'hjIdx := by
          congr 1
        rw [hgetJ]
        by_cases hne : (cells.getD (sectors[sf + j]'hjIdx).cellBelow default).keep3d ≠
            (cells.getD (sectors[sf + j]'hjIdx).cellAbove default).keep3d
        · have hSurvS : atotalBranchSurviving cells sectors sf (j + 1) =
              atotalBranchSurviving cells sectors sf j ++
                [(sf + j, sectors[sf + j]'hjIdx,
                  (cells.getD (sectors[sf + j]'hjIdx).cellBelow default).keep3d,
                  (cells.getD (sectors[sf + j]'hjIdx).cellAbove default).keep3d)] := by
            change (if (cells.getD (sectors.getD (sf + j) default).cellBelow default).keep3d !=
                       (cells.getD (sectors.getD (sf + j) default).cellAbove default).keep3d then
                    atotalBranchSurviving cells sectors sf j ++
                      [(sf + j, sectors.getD (sf + j) default,
                        (cells.getD (sectors.getD (sf + j) default).cellBelow default).keep3d,
                        (cells.getD (sectors.getD (sf + j) default).cellAbove default).keep3d)]
                    else atotalBranchSurviving cells sectors sf j) = _
            rw [hsecD, bne_iff_ne.mpr hne]; rfl
          rw [hSurvS]
          constructor
          · simp only [List.length_append, List.length_singleton]
            split at hpar <;> split <;> omega
          · intro p hp
            by_cases hplast : p < (atotalBranchSurviving cells sectors sf j).length
            · rw [List.getElem_append_left hplast]; exact halt p hplast
            · have hpeq : p = (atotalBranchSurviving cells sectors sf j).length := by
                simp only [List.length_append, List.length_singleton] at hp; omega
              subst hpeq
              rw [List.getElem_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              refine ⟨hkbLe, hkaLe, hne, ?_⟩
              split at hpar <;> split <;> omega
        · have heq : (cells.getD (sectors[sf + j]'hjIdx).cellBelow default).keep3d =
              (cells.getD (sectors[sf + j]'hjIdx).cellAbove default).keep3d := by omega
          have hSurvS : atotalBranchSurviving cells sectors sf (j + 1) =
              atotalBranchSurviving cells sectors sf j := by
            change (if (cells.getD (sectors.getD (sf + j) default).cellBelow default).keep3d !=
                       (cells.getD (sectors.getD (sf + j) default).cellAbove default).keep3d then
                    atotalBranchSurviving cells sectors sf j ++
                      [(sf + j, sectors.getD (sf + j) default,
                        (cells.getD (sectors.getD (sf + j) default).cellBelow default).keep3d,
                        (cells.getD (sectors.getD (sf + j) default).cellAbove default).keep3d)]
                    else atotalBranchSurviving cells sectors sf j) = _
            rw [hsecD, heq]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rw [hSurvS, ← heq]; exact ⟨hpar, halt⟩

/-- **Exact Even Boundary Parity & Alternating Transitions on Every Branch**:
Around ANY valid cyclic 3-cell alternation ring (`deg ≥ 2`, transverse, Viviani cusp, or
arbitrary-order tangent), the number of surviving regularized boundary sheets is ALWAYS EVEN (`2k`)
and transitions strictly alternate `(0→1)` and `(1→0)`! -/
public theorem atotal_branch_even_parity {cells : List AtotalCadCell3Model}
    {sectors : List AtotalJetSectorModel} {sf sd : Nat}
    (hring : AtotalBranchRingWf cells sectors sf sd) :
    let surv := atotalBranchSurviving cells sectors sf sd
    surv.length % 2 = 0 ∧
    (∀ (p : Nat) (hp : p < surv.length),
      let (_, _, kb, ka) := surv[p]'hp
      kb ≤ 1 ∧ ka ≤ 1 ∧ kb ≠ ka ∧
      kb = if p % 2 = 0 then (surv[0]'(by omega)).2.2.1
           else 1 - (surv[0]'(by omega)).2.2.1) := by
  have hsd := hring.2.2.1
  have hle := hring.2.2.2.1
  obtain ⟨hpar, halt⟩ := atotalBranchSurviving_parity_alt cells sectors sf sd hring sd
    (by omega) (Nat.le_refl _)
  have hwrap := hring.2.2.2.2.2.2 (by omega) (by omega)
  dsimp only at hpar halt ⊢
  simp only [hwrap, ↓reduceIte] at hpar
  refine ⟨hpar, fun p hp => ?_⟩
  have h0 := halt 0 (by omega)
  have hp' := halt p hp
  simp only [Nat.zero_mod, ↓reduceIte] at h0
  rw [← h0.2.2.2] at hp'
  exact hp'

private theorem atotalPairSlot_props {m firstKb p : Nat} (hm : m % 2 = 0) (hp : p < m) :
    let q := atotalPairSlot m firstKb p
    q < m ∧ q ≠ p ∧ atotalPairSlot m firstKb q = p ∧
    atotalShellPairIdx m firstKb q = atotalShellPairIdx m firstKb p ∧
    q % 2 ≠ p % 2 := by
  unfold atotalPairSlot atotalShellPairIdx; dsimp only
  by_cases hfk : firstKb == 0
  · simp only [hfk, ↓reduceIte]
    by_cases he : p % 2 = 0
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      have h1 : (p + 1) % 2 = 1 := by omega
      simp only [h1, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · have h1 : p % 2 = 1 := by omega
      simp only [h1, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have h2 : (p - 1) % 2 = 0 := by omega
      simp only [h2, beq_self_eq_true, ↓reduceIte]
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · simp only [hfk, Bool.false_eq_true, ↓reduceIte]
    by_cases hp0 : p = 0
    · subst hp0
      have hm2 : 2 ≤ m := by omega
      have h1 : (m - 1 == 0) = false := by simp; omega
      have h2 : (m - 1 + 1 == m) = true := by simp; omega
      simp only [beq_self_eq_true, ↓reduceIte, h1, Bool.false_eq_true, h2]
      refine ⟨by omega, by omega, trivial, by omega, by omega⟩
    · by_cases hpm : p + 1 = m
      · have h0ne : ¬ (p == 0) = true := by simp [hp0]
        simp only [h0ne, Bool.false_eq_true, ↓reduceIte, hpm, beq_self_eq_true]
        refine ⟨by omega, by omega, by omega, by omega, by omega⟩
      · have h0ne : ¬ (p == 0) = true := by simp [hp0]
        have hmne : ¬ (p + 1 == m) = true := by simp [hpm]
        simp only [h0ne, hmne, Bool.false_eq_true, ↓reduceIte]
        by_cases ho : p % 2 = 1
        · simp only [ho, beq_self_eq_true, ↓reduceIte]
          have hq0 : ¬ (p + 1 == 0) = true := by simp
          have hqm : ¬ (p + 1 + 1 == m) = true := by simp; omega
          have hqe : ¬ ((p + 1) % 2 == 1) = true := by simp; omega
          simp only [hq0, hqm, hqe, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by omega, by omega, by omega, by omega, by omega⟩
        · have he : p % 2 = 0 := by omega
          have ho' : ¬ (p % 2 == 1) = true := by simp [he]
          simp only [ho', Bool.false_eq_true, ↓reduceIte]
          have hq0 : ¬ (p - 1 == 0) = true := by simp; omega
          have hqm : ¬ (p - 1 + 1 == m) = true := by simp; omega
          have hqo : ((p - 1) % 2 == 1) = true := by simp; omega
          simp only [hq0, hqm, Bool.false_eq_true, ↓reduceIte, hqo]
          refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem atotal_pinch_twins_of_surv
    (surv : List (Nat × AtotalJetSectorModel × Nat × Nat))
    (heven : surv.length % 2 = 0)
    (halt : ∀ (p : Nat) (hp : p < surv.length),
      let (_, _, kb, ka) := surv[p]'hp
      kb ≤ 1 ∧ ka ≤ 1 ∧ kb ≠ ka ∧
      kb = if p % 2 = 0 then (surv[0]'(by omega)).2.2.1
           else 1 - (surv[0]'(by omega)).2.2.1) :
    let m := surv.length
    let firstKb := match surv[0]? with | some (_, _, kb, _) => kb | none => 0
    AtotalPinchTwinsValid ((List.range m).map fun p =>
      let (idx, s, kb, _) := surv.getD p (0, default, 0, 0)
      let tw := atotalPairSlot m firstKb p
      let (twIdx, _, _, _) := surv.getD tw (0, default, 0, 0)
      { branchId := s.branchId, slotIdx := p, sectorIdx := idx, faceId := s.faceId,
        twinSlot := tw, twinSec := twIdx, shellPair := atotalShellPairIdx m firstKb p,
        orient := if kb == 1 then 1 else -1 }) := by
  dsimp only
  unfold AtotalPinchTwinsValid
  simp only [List.length_map, List.length_range]
  refine ⟨heven, fun p hp => ?_⟩
  let firstKb := match surv[0]? with | some (_, _, kb, _) => kb | none => 0
  obtain ⟨hqLt, hqNe, hqInv, hqSh, hqPar⟩ :=
    atotalPairSlot_props (firstKb := firstKb) heven hp
  have hP := halt p hp
  have hQ := halt (atotalPairSlot surv.length firstKb p) hqLt
  have hGetP : surv.getD p (0, default, 0, 0) = surv[p]'hp := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl
  have hGetQ : surv.getD (atotalPairSlot surv.length firstKb p) (0, default, 0, 0) =
      surv[atotalPairSlot surv.length firstKb p]'hqLt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqLt]; rfl
  simp only [List.getElem_map, List.getElem_range]
  refine ⟨trivial, hqLt, hqNe, ?_, fun htw => ?_⟩
  · split <;> simp
  · refine ⟨hqInv, ?_, hqSh, ?_⟩
    · rw [hqInv]
    · rw [hGetP, hGetQ]
      have hkbP : (surv[p]'hp).2.2.1 =
          if p % 2 = 0 then (surv[0]'(by omega)).2.2.1 else 1 - (surv[0]'(by omega)).2.2.1 :=
        hP.2.2.2
      have hkbQ : (surv[atotalPairSlot surv.length firstKb p]'hqLt).2.2.1 =
          if atotalPairSlot surv.length firstKb p % 2 = 0 then (surv[0]'(by omega)).2.2.1
          else 1 - (surv[0]'(by omega)).2.2.1 := hQ.2.2.2
      have h0Le : (surv[0]'(by omega)).2.2.1 ≤ 1 := (halt 0 (by omega)).1
      have hOpp : (surv[atotalPairSlot surv.length firstKb p]'hqLt).2.2.1 =
          1 - (surv[p]'hp).2.2.1 := by
        by_cases hpE : p % 2 = 0
        · have hqO : atotalPairSlot surv.length firstKb p % 2 ≠ 0 := by omega
          simp only [hpE, ↓reduceIte] at hkbP; simp only [hqO, ↓reduceIte] at hkbQ; omega
        · have hqE : atotalPairSlot surv.length firstKb p % 2 = 0 := by omega
          simp only [hpE, ↓reduceIte] at hkbP; simp only [hqE, ↓reduceIte] at hkbQ; omega
      have hPLe : (surv[p]'hp).2.2.1 ≤ 1 := hP.1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hPLe with h0 | h1
      · rw [hOpp, h0]; rfl
      · rw [hOpp, h1]; rfl

/-- **Exact `2k`-Sheet Cellular Pinch Manifold Twin Involution**:
For ANY valid branch (`k = 0, 1, 2, ...`, including Viviani cusps & tangent sphere pinches!),
`atotalDecomposeBranchPinch` emits an exact even-length manifold twin involution
(`twin[twin[p]] = p`, `twin[p] ≠ p`, `orient[twin[p]] = -orient[p]`, matching `shellPair`)! -/
public theorem atotal_pinch_twins_involution {cells : List AtotalCadCell3Model}
    {sectors : List AtotalJetSectorModel} {sf sd : Nat}
    (hring : AtotalBranchRingWf cells sectors sf sd) :
    AtotalPinchTwinsValid (atotalDecomposeBranchPinch cells sectors sf sd) := by
  obtain ⟨heven, halt⟩ := atotal_branch_even_parity hring
  exact atotal_pinch_twins_of_surv (atotalBranchSurviving cells sectors sf sd) heven halt

private theorem list_nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
      obtain ⟨hnotmem, hndxs⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, list_nodup_map_on hndxs (fun a ha b hb =>
        hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
      intro hmem
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
      have hxy := hinj y (List.mem_cons_of_mem _ hy) x (by simp) hfy
      subst hxy; exact hnotmem hy

private theorem fixed_point_free_invol_even_and_bal {n : Nat}
    (act : Nat → Bool) (dir : Nat → Nat) (tag : Nat → Nat) (pair : Nat → Nat)
    (hInv : ∀ j, j < n → act j = true →
      pair j < n ∧ pair j ≠ j ∧ act (pair j) = true ∧
      pair (pair j) = j ∧ tag (pair j) = tag j ∧ dir (pair j) = 1 - dir j ∧ dir j ≤ 1) :
    ((List.range n).filter (fun j => act j)).length % 2 = 0 ∧
    ∀ t : Nat,
      ((List.range n).filter (fun j => act j && decide (tag j = t) && decide (dir j = 1))).length =
      ((List.range n).filter
        (fun j => act j && decide (tag j = t) && decide (dir j = 0))).length := by
  have hBij : ∀ (P Q : Nat → Bool) (f : Nat → Nat),
      (∀ j, j < n → P j = true → f j < n ∧ Q (f j) = true ∧ f (f j) = j) →
      (∀ j, j < n → Q j = true → f j < n ∧ P (f j) = true ∧ f (f j) = j) →
      ((List.range n).filter P).length = ((List.range n).filter Q).length := by
    intro P Q f hPQ hQP
    have hLe : ∀ (A B : Nat → Bool) (g : Nat → Nat),
        (∀ j, j < n → A j = true → g j < n ∧ B (g j) = true ∧ g (g j) = j) →
        ((List.range n).filter A).length ≤ ((List.range n).filter B).length := by
      intro A B g hAB
      let lA := (List.range n).filter A
      let lB := (List.range n).filter B
      have hSub : ∀ x, x ∈ lA.map g → x ∈ lB := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have hy' := List.mem_filter.mp hy
        have hyn := List.mem_range.mp hy'.1
        obtain ⟨hgn, hBg, _⟩ := hAB y hyn hy'.2
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hgn, hBg⟩
      have hNodup : (lA.map g).Nodup := by
        have hNdA : lA.Nodup := (List.nodup_range).filter _
        refine list_nodup_map_on hNdA fun x hx y hy hgx => ?_
        have hx' := List.mem_filter.mp hx
        have hy' := List.mem_filter.mp hy
        have h1 := (hAB x (List.mem_range.mp hx'.1) hx'.2).2.2
        have h2 := (hAB y (List.mem_range.mp hy'.1) hy'.2).2.2
        rw [← h1, hgx, h2]
      have hLen := List.Nodup.length_le_of_subset hNodup hSub
      rwa [List.length_map] at hLen
    exact Nat.le_antisymm (hLe P Q f hPQ) (hLe Q P f hQP)
  have hDirEq :
      ((List.range n).filter (fun j => act j && decide (dir j = 1))).length =
      ((List.range n).filter (fun j => act j && decide (dir j = 0))).length := by
    apply hBij _ _ pair
    · intro j hj hP
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨h1, _, h3, h4, _, h6, _⟩ := hInv j hj hP.1
      exact ⟨h1, by simp [h3, h6, hP.2], h4⟩
    · intro j hj hQ
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
      obtain ⟨h1, _, h3, h4, _, h6, _⟩ := hInv j hj hQ.1
      exact ⟨h1, by simp [h3, h6, hQ.2], h4⟩
  have hPart : ∀ (l : List Nat),
      (∀ j ∈ l, act j = true → dir j ≤ 1) →
      (l.filter act).length =
        (l.filter (fun j => act j && decide (dir j = 1))).length +
        (l.filter (fun j => act j && decide (dir j = 0))).length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
        intro hd
        have hxs := ih (fun j hj => hd j (List.mem_cons_of_mem _ hj))
        simp only [List.filter_cons]
        by_cases ha : act x = true
        · have hdx := hd x (by simp) ha
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdx with h0 | h1
          · simp [ha, h0]; omega
          · simp [ha, h1]; omega
        · have haf : act x = false := Bool.eq_false_iff.mpr ha
          simp [haf]; exact hxs
  have hEven : ((List.range n).filter act).length % 2 = 0 := by
    have hp := hPart (List.range n) (fun j hj ha =>
      (hInv j (List.mem_range.mp hj) ha).2.2.2.2.2.2)
    rw [hp, hDirEq]; omega
  refine ⟨hEven, fun t => ?_⟩
  apply hBij _ _ pair
  · intro j hj hP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨h1, _, h3, h4, h5, h6, _⟩ := hInv j hj hP.1.1
    exact ⟨h1, by simp [h3, h5, h6, hP.1.2, hP.2], h4⟩
  · intro j hj hQ
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
    obtain ⟨h1, _, h3, h4, h5, h6, _⟩ := hInv j hj hQ.1.1
    exact ⟨h1, by simp [h3, h5, h6, hQ.1.2, hQ.2], h4⟩

/-- **Triple-Surface (`d ≥ 3`) & High-Valence Vertex-Star Link Balance (`∂(∂C) = 0`)**:
For ANY vertex `v` passing `AtotalOneVertStarOk` (including `d = 3, 4, ...` triple/quadruple-surface
singular vertices and isolated tangent poles!):
1. Total surviving boundary incidence degree at `v` is ALWAYS EVEN!
2. For EVERY sheet `sid`, surviving incoming degree `in_deg(v, sid)` equals surviving outgoing
   degree `out_deg(v, sid)`! -/
public theorem atotal_triple_vertex_star_balanced
    {cells : List AtotalCadCell3Model} {sheets : List AtotalSheetModel}
    {nBranches vIdx : Nat} {vt : AtotalVertStarModel} {incids : List AtotalVertIncidModel}
    (hok : AtotalOneVertStarOk cells sheets nBranches vt incids vIdx) :
    let survFn (j : Nat) : Bool :=
      let inc := incids.getD (vt.incFirst + j) default
      let sh := sheets.getD inc.sheetId default
      (cells.getD sh.cellBelow default).keep3d != (cells.getD sh.cellAbove default).keep3d
    let dirFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).dirIn
    let shFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).sheetId
    ((List.range vt.incCount).filter survFn).length % 2 = 0 ∧
    ∀ sid : Nat,
      ((List.range vt.incCount).filter (fun j => survFn j && decide (shFn j = sid) &&
        decide (dirFn j = 1))).length =
      ((List.range vt.incCount).filter (fun j => survFn j && decide (shFn j = sid) &&
        decide (dirFn j = 0))).length := by
  dsimp only
  apply fixed_point_free_invol_even_and_bal
    (pair := fun j => (incids.getD (vt.incFirst + j) default).pairIdx)
  intro j hj hsurv
  have hidx : vt.incFirst + j < incids.length := by have := hok.2.2.2.2.1; omega
  have hincD : incids.getD (vt.incFirst + j) default = incids[vt.incFirst + j]'hidx := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
  have hJ := hok.2.2.2.2.2.2 j hj hidx
  have hs : (incids[vt.incFirst + j]'hidx).sheetId < sheets.length := hJ.2.2.1
  have hshD : sheets.getD (incids[vt.incFirst + j]'hidx).sheetId default =
      sheets[(incids[vt.incFirst + j]'hidx).sheetId]'hs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]; rfl
  have hSh := hJ.2.2.2.2.2 hs
  rw [hincD, hshD] at hsurv
  have hne : (cells.getD (sheets[(incids[vt.incFirst + j]'hidx).sheetId]'hs).cellBelow
        default).keep3d ≠
      (cells.getD (sheets[(incids[vt.incFirst + j]'hidx).sheetId]'hs).cellAbove default).keep3d :=
    bne_iff_ne.mp hsurv
  obtain ⟨hpiLt, hpiNe, hPair⟩ := hSh.2.2.2.2.2 hne
  have hpidx : vt.incFirst + (incids[vt.incFirst + j]'hidx).pairIdx < incids.length := by
    have := hok.2.2.2.2.1; omega
  have hprD : incids.getD (vt.incFirst + (incids[vt.incFirst + j]'hidx).pairIdx) default =
      incids[vt.incFirst + (incids[vt.incFirst + j]'hidx).pairIdx]'hpidx := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpidx]; rfl
  obtain ⟨_, hShEq, hDirEq, hPairInv⟩ := hPair hpidx
  simp only [hincD, hprD, hShEq, hshD]
  exact ⟨hpiLt, hpiNe, hsurv, hPairInv, trivial, hDirEq, hJ.2.2.2.1⟩

/-! ## 5. Flagship Conditional Totality Theorem (`analyticTotal_conditional_totality_set3`) -/

private theorem atotalSortAllBranchesAux_total
    (sectors : List AtotalJetSectorModel) (branches : List AtotalBranchModel)
    (hval : ∀ i (hi : i < sectors.length), atotalJetValid (sectors[i]'hi))
    (hbr : ∀ (b : Nat) (hb : b < branches.length),
      let br := branches[b]'hb
      2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
      AtotalJetsDistinct ((sectors.drop br.sectorFirst).take br.sectorDeg))
    (hsecMax : sectors.length ≤ atotalMaxSectors) :
    ∃ out, atotalSortAllBranchesAux sectors branches = some out ∧
      ∀ (b : Nat) (hb : b < branches.length),
        let br := branches[b]'hb
        let slice := (sectors.drop br.sectorFirst).take br.sectorDeg
        ∃ s', atotalSortJetSectors slice = some s' ∧
          List.Perm slice s' ∧ AtotalStrictlySorted s' := by
  induction branches with
  | nil => exact ⟨[], rfl, fun _ hb => by simp at hb⟩
  | cons br rest ih =>
      have h0 := hbr 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      let slice := (sectors.drop br.sectorFirst).take br.sectorDeg
      have hlen : slice.length = br.sectorDeg := by
        simp [slice]; omega
      have hvalS : ∀ i (hi : i < slice.length), atotalJetValid (slice[i]'hi) := by
        intro i hi
        have heq : slice[i]'hi = sectors[br.sectorFirst + i]'(by omega) := by
          simp [slice]
        rw [heq]; exact hval _ _
      obtain ⟨s', hs', hp', hl', hsort'⟩ :=
        atotal_sort_jet_sectors_total (by omega) (by omega) hvalS h0.2.2
      obtain ⟨r', hr', hall⟩ := ih (fun b hb => hbr (b + 1) (by simp; omega))
      refine ⟨s' ++ r', ?_, ?_⟩
      · simp [atotalSortAllBranchesAux, slice, hs', hr']
      · intro b hb
        cases b with
        | zero => exact ⟨s', hs', hp', hsort'⟩
        | succ b' => exact hall b' (by simp at hb; omega)

private theorem atotalDecomposeAllPinches_len_le
    (cells : List AtotalCadCell3Model) (branches : List AtotalBranchModel)
    (sectors : List AtotalJetSectorModel) :
    (atotalDecomposeAllPinches cells branches sectors).length ≤
      atotalBranchSecPrefix branches branches.length := by
  have aux : ∀ (bs : List AtotalBranchModel),
      (bs.flatMap fun br =>
        atotalDecomposeBranchPinch cells sectors br.sectorFirst br.sectorDeg).length ≤
      bs.foldl (fun acc br => acc + br.sectorDeg) 0 := by
    intro bs
    have hfold : ∀ init, (bs.flatMap fun br =>
        atotalDecomposeBranchPinch cells sectors br.sectorFirst br.sectorDeg).length + init ≤
        bs.foldl (fun acc br => acc + br.sectorDeg) init := by
      induction bs with
      | nil => intro init; simp
      | cons br rest ih =>
          intro init
          simp only [List.flatMap_cons, List.length_append, List.foldl_cons]
          have h1 : (atotalDecomposeBranchPinch cells sectors br.sectorFirst br.sectorDeg).length ≤
              br.sectorDeg := by
            unfold atotalDecomposeBranchPinch; simp only [List.length_map, List.length_range]
            exact atotalBranchSurviving_len_le cells sectors br.sectorFirst br.sectorDeg
          have h2 := ih (init + br.sectorDeg)
          omega
    simpa using hfold 0
  have hpreEq : ∀ (bs : List AtotalBranchModel) (k : Nat), k ≤ bs.length →
      atotalBranchSecPrefix bs k = (bs.take k).foldl (fun acc br => acc + br.sectorDeg) 0 := by
    intro bs k; induction k with
    | zero => intro _; simp [atotalBranchSecPrefix]
    | succ j ih =>
        intro hj
        rw [atotalBranchSecPrefix, List.getElem?_eq_getElem (by omega),
          List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
          List.foldl_nil, ih (by omega)]
  have hfin := hpreEq branches branches.length (Nat.le_refl _)
  rw [List.take_length] at hfin
  rw [hfin]; exact aux branches

/-- **Flagship Track-`T2b` Conditional Geometric Totality Theorem**:
For ANY valid 3D analytic Collins CAD cell-stack (`AtotalCadWf`), sign-invariant semantic partition
of regular-closed solids `A, B` (`AtotalCad3DSemantic`), valid separating sheets (`AtotalSheetsWf`),
valid curve branches with pairwise distinct order-8 contact jets (`AtotalJetsDistinct`) whose sorted
rings alternate 3-cells, valid vertex stars (`d ≥ 3` triple-surface vertices allowed!), any
`op ∈ {UNION, INTER, DIFF}`, and sufficient output capacities (`sheets.length ≤ capFaces`,
`sectors.length ≤ capTwins`):
1. `AtotalPipelineAllOk` holds (`brep_atotal_run_boolean_pipeline` is guaranteed to return
   `BREP_OK = 1` — **ZERO geometric failure exits**!).
2. `atotalRunPipeline` produces `some res` with exact `SetEq3` against
   `RegOp (atotalOpOfNat op) A B`.
3. Exact 2-chain boundary flux conservation (`atotalTotalCellsFlux = atotalTotalBoundaryFlux`,
   all internal/osculating walls cancelled).
4. Every branch's output sectors are strictly ordered under `atotalJetLt` and emit an exact
   manifold twin involution (`AtotalPinchTwinsValid`, even at `k ≥ 2` tangent/Viviani pinches!).
5. Every vertex star (including `d ≥ 3` triple-surface vertices) is link-sphere balanced
   (`∂(∂C) = 0`, even total degree & `in_deg = out_deg` per surviving sheet)! -/
public theorem analyticTotal_conditional_totality_set3
    {base : List AtotalBaseCell2DModel} {cells : List AtotalCadCell3Model}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {branches : List AtotalBranchModel} {sectors : List AtotalJetSectorModel}
    {verts : List AtotalVertStarModel} {incids : List AtotalVertIncidModel}
    {A B K : Set3} {cellRegion : Nat → Set3}
    {op capFaces capTwins : Nat}
    (hop : op ≤ 2)
    (hCadWf : AtotalCadWf base cells adjs)
    (hSem : AtotalCad3DSemantic base cells A B K cellRegion)
    (hSheets : AtotalSheetsWf (atotalRegularizeBool3D base cells adjs op) sheets)
    (hBrWf : AtotalBranchesWf branches sectors.length verts.length)
    (hSecVal : ∀ i (hi : i < sectors.length), atotalJetValid (sectors[i]'hi))
    (hSecDist : ∀ (b : Nat) (hb : b < branches.length),
      let br := branches[b]'hb
      AtotalJetsDistinct ((sectors.drop br.sectorFirst).take br.sectorDeg))
    (hSortedRings : ∀ sectors', atotalSortAllBranchesAux sectors branches = some sectors' →
      AtotalAllBranchRingsWf (atotalRegularizeBool3D base cells adjs op) branches sectors')
    (hVertStars : AtotalVertStarsOk (atotalRegularizeBool3D base cells adjs op)
      sheets branches.length verts incids)
    (hCapF : sheets.length ≤ capFaces ∧ capFaces ≤ atotalMaxSheets)
    (hCapT : sectors.length ≤ capTwins ∧ capTwins ≤ atotalMaxSectors) :
    AtotalPipelineAllOk base cells adjs sheets branches sectors verts incids
      op atotalCtxActive capFaces capTwins ∧
    ∃ res : AtotalPipelineResult,
      atotalRunPipeline base cells adjs sheets branches sectors op = some res ∧
      SetEq3 (atotalKeptSolidSet3 base res.cells3 cellRegion) (RegOp (atotalOpOfNat op) A B) ∧
      (∀ fluxFn : Nat → CReal,
        atotalTotalCellsFlux res.cells3 fluxFn sheets =
          atotalTotalBoundaryFlux fluxFn res.bndFaces) ∧
      (∀ (b : Nat) (hb : b < branches.length),
        let br := branches[b]'hb
        AtotalPinchTwinsValid
          (atotalDecomposeBranchPinch res.cells3 res.sectors br.sectorFirst br.sectorDeg)) ∧
      (∀ (v : Nat) (hv : v < verts.length),
        let vt := verts[v]'hv
        let survFn (j : Nat) : Bool :=
          let inc := incids.getD (vt.incFirst + j) default
          let sh := sheets.getD inc.sheetId default
          (res.cells3.getD sh.cellBelow default).keep3d !=
            (res.cells3.getD sh.cellAbove default).keep3d
        let dirFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).dirIn
        let shFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).sheetId
        ((List.range vt.incCount).filter survFn).length % 2 = 0 ∧
        ∀ sid : Nat,
          ((List.range vt.incCount).filter (fun j => survFn j && decide (shFn j = sid) &&
            decide (dirFn j = 1))).length =
          ((List.range vt.incCount).filter (fun j => survFn j && decide (shFn j = sid) &&
            decide (dirFn j = 0))).length) := by
  let cells' := atotalRegularizeBool3D base cells adjs op
  obtain ⟨sectors', hSortAll, _⟩ := atotalSortAllBranchesAux_total sectors branches hSecVal
    (fun b hb => let h := hBrWf.2.2.2.1 b hb; ⟨h.2.2.1, h.2.2.2.1, hSecDist b hb⟩) hBrWf.2.1
  have hRings := hSortedRings sectors' hSortAll
  have hBndLen : (atotalExtractRegBoundary cells' sheets).length ≤ capFaces :=
    Nat.le_trans (atotalExtractRegBoundary_len_le cells' sheets) hCapF.1
  have hTwinLen : (atotalDecomposeAllPinches cells' branches sectors').length ≤ capTwins := by
    have h1 := atotalDecomposeAllPinches_len_le cells' branches sectors'
    rw [hBrWf.2.2.2.2] at h1; exact Nat.le_trans h1 hCapT.1
  have hAllOk : AtotalPipelineAllOk base cells adjs sheets branches sectors verts incids
      op atotalCtxActive capFaces capTwins :=
    ⟨hop, rfl, hCadWf, hSheets, hCapF.2, hBndLen, ⟨hBrWf, hSecVal, by rw [hSortAll]; rfl⟩,
     sectors', hSortAll, hRings, hCapT.2, hTwinLen, hVertStars⟩
  have hReg := atotal_regularize_kills_zero_measure_artifacts hop hCadWf hSem
  refine ⟨hAllOk,
    { cells3 := cells', sectors := sectors',
      bndFaces := atotalExtractRegBoundary cells' sheets,
      twins := atotalDecomposeAllPinches cells' branches sectors' },
    by simp [atotalRunPipeline, cells', hSortAll], hReg.1,
    fun fluxFn => (atotal_extract_boundary_flux_cancel hSheets fluxFn).2,
    fun b hb => atotal_pinch_twins_involution (hRings.2.2.2.2.1 b hb).2.2.2,
    fun v hv => atotal_triple_vertex_star_balanced (hVertStars.2.2.2.2.2.2.1 v hv).2⟩

/-! ## 5b. Pure Functional Step & Partition Lemmas (for WP Composition) -/

public theorem atotalClassifyCell_keep3d_le1 (base : List AtotalBaseCell2DModel)
    (op : Nat) (cl : AtotalCadCell3Model) :
    (atotalClassifyCell base op cl).keep3d ≤ 1 := by
  unfold atotalClassifyCell; dsimp only; split
  · dsimp only [atotalBoolOpBit]; split <;> (try split) <;> (try split) <;> omega
  · dsimp only; omega

public theorem atotalClassifyOpenCells_prefix_step
    (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model) (op c : Nat)
    (hc : c < cells.length) :
    ((cells.take c).map (atotalClassifyCell base op) ++ cells.drop c).set c
      (atotalClassifyCell base op (cells[c]'hc)) =
    (cells.take (c + 1)).map (atotalClassifyCell base op) ++ cells.drop (c + 1) := by
  have hlen : ((cells.take c).map (atotalClassifyCell base op)).length = c := by
    simp [Nat.min_eq_left (Nat.le_of_lt hc)]
  have hlen1 : ((cells.take (c + 1)).map (atotalClassifyCell base op)).length = c + 1 := by
    simp [Nat.min_eq_left hc]
  apply List.ext_getElem (by simp; omega)
  intro k hk1 hk2
  by_cases hkc : k = c
  · subst hkc
    rw [List.getElem_set_self, List.getElem_append_left (by omega), List.getElem_map,
      List.getElem_take]
  · rw [List.getElem_set_ne (by omega)]
    by_cases hkl : k < c
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        List.getElem_drop, List.getElem_drop]
      congr 1; omega

public theorem atotalPropagateClosure_take_step
    (cells : List AtotalCadCell3Model) (adjs : List AtotalCadAdjModel) (a : Nat)
    (ha : a < adjs.length) :
    atotalPropAdjStep (atotalPropagateClosure cells (adjs.take a)) (adjs[a]'ha) =
      atotalPropagateClosure cells (adjs.take (a + 1)) := by
  unfold atotalPropagateClosure
  rw [List.take_succ_eq_append_getElem ha, List.foldl_append, List.foldl_cons, List.foldl_nil]

public theorem atotalExtractRegBoundaryAux_append (cells : List AtotalCadCell3Model)
    (xs ys : List AtotalSheetModel) (k : Nat) :
    atotalExtractRegBoundaryAux cells (xs ++ ys) k =
      atotalExtractRegBoundaryAux cells xs k ++
      atotalExtractRegBoundaryAux cells ys
        (k + (atotalExtractRegBoundaryAux cells xs k).length) := by
  induction xs generalizing k with
  | nil => simp [atotalExtractRegBoundaryAux]
  | cons sh rest ih =>
      simp only [List.cons_append, atotalExtractRegBoundaryAux]
      split
      · simp only [List.length_cons, List.cons_append]
        rw [ih (k + 1), Nat.add_assoc, Nat.add_comm 1]
      · exact ih k

public theorem atotalExtractRegBoundary_take_step (cells : List AtotalCadCell3Model)
    (sheets : List AtotalSheetModel) (s : Nat) (hs : s < sheets.length) :
    let prev := atotalExtractRegBoundaryAux cells (sheets.take s) 0
    let sh := sheets[s]'hs
    let kb := (cells.getD sh.cellBelow default).keep3d
    let ka := (cells.getD sh.cellAbove default).keep3d
    atotalExtractRegBoundaryAux cells (sheets.take (s + 1)) 0 =
      if kb ≠ ka then
        prev ++ [if kb = 1 then
            { outId := prev.length, sheetId := sh.sheetId, surfId := sh.surfId,
              cellIn := sh.cellBelow, cellOut := sh.cellAbove, orient := 1,
              uvLoopId := sh.uvLoopId, flags := atotalFlagActive }
          else
            { outId := prev.length, sheetId := sh.sheetId, surfId := sh.surfId,
              cellIn := sh.cellAbove, cellOut := sh.cellBelow, orient := -1,
              uvLoopId := sh.uvLoopId, flags := atotalFlagActive }]
      else prev := by
  dsimp only
  rw [List.take_succ_eq_append_getElem hs, atotalExtractRegBoundaryAux_append, Nat.zero_add]
  simp only [atotalExtractRegBoundaryAux]
  by_cases hne : (cells.getD (sheets[s]'hs).cellBelow default).keep3d ≠
      (cells.getD (sheets[s]'hs).cellAbove default).keep3d
  · simp only [bne_iff_ne.mpr hne, ite_eq_left_iff.mpr (fun h => absurd hne h), ↓reduceIte]
    by_cases h1 : (cells.getD (sheets[s]'hs).cellBelow default).keep3d = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
    · simp only [beq_eq_false_iff_ne.mpr h1, h1, Bool.false_eq_true, ↓reduceIte]
  · have heq : (cells.getD (sheets[s]'hs).cellBelow default).keep3d =
        (cells.getD (sheets[s]'hs).cellAbove default).keep3d := by omega
    simp only [heq, bne_self_eq_false, Bool.false_eq_true, ne_eq, not_true_eq_false, ↓reduceIte,
      List.append_nil]

public theorem atotalExtractRegBoundary_prefix_le (cells : List AtotalCadCell3Model)
    (sheets : List AtotalSheetModel) (s : Nat) :
    (atotalExtractRegBoundaryAux cells (sheets.take s) 0).length ≤
      (atotalExtractRegBoundary cells sheets).length := by
  unfold atotalExtractRegBoundary
  rw [congrArg (fun l => atotalExtractRegBoundaryAux cells l 0)
    (List.take_append_drop s sheets).symm, atotalExtractRegBoundaryAux_append, List.length_append]
  omega

public theorem atotalBranchSecPrefix_step (branches : List AtotalBranchModel) (b : Nat)
    (hb : b < branches.length) :
    atotalBranchSecPrefix branches (b + 1) =
      atotalBranchSecPrefix branches b + (branches[b]'hb).sectorDeg := by
  rw [atotalBranchSecPrefix, List.getElem?_eq_getElem hb]

public theorem atotalSortAllBranchesAux_append (sectors : List AtotalJetSectorModel)
    (xs ys : List AtotalBranchModel) :
    atotalSortAllBranchesAux sectors (xs ++ ys) =
      match atotalSortAllBranchesAux sectors xs, atotalSortAllBranchesAux sectors ys with
      | some a, some b => some (a ++ b) | _, _ => none := by
  induction xs with
  | nil => simp only [List.nil_append, atotalSortAllBranchesAux]
           cases atotalSortAllBranchesAux sectors ys <;> simp
  | cons br rest ih =>
      simp only [List.cons_append, atotalSortAllBranchesAux, ih]
      cases atotalSortJetSectors ((sectors.drop br.sectorFirst).take br.sectorDeg) with
      | none => simp
      | some _ => cases atotalSortAllBranchesAux sectors rest with
        | none => simp
        | some _ => cases atotalSortAllBranchesAux sectors ys <;> simp [List.append_assoc]

public theorem atotalSortAllBranchesAux_none_of_elem_none (sectors : List AtotalJetSectorModel)
    (branches : List AtotalBranchModel) (b : Nat) (hb : b < branches.length)
    (hnone : atotalSortJetSectors
      ((sectors.drop (branches[b]'hb).sectorFirst).take (branches[b]'hb).sectorDeg) = none) :
    atotalSortAllBranchesAux sectors branches = none := by
  have hsp : branches = branches.take b ++ (branches[b]'hb :: branches.drop (b + 1)) := by
    rw [← List.drop_eq_getElem_cons hb, List.take_append_drop]
  rw [congrArg (atotalSortAllBranchesAux sectors) hsp, atotalSortAllBranchesAux_append]
  simp only [atotalSortAllBranchesAux, hnone]
  cases atotalSortAllBranchesAux sectors (branches.take b) <;> rfl

public theorem atotalDecomposeBranchPinch_len (cells : List AtotalCadCell3Model)
    (sectors : List AtotalJetSectorModel) (sf sd : Nat) :
    (atotalDecomposeBranchPinch cells sectors sf sd).length =
      (atotalBranchSurviving cells sectors sf sd).length := by simp [atotalDecomposeBranchPinch]

public theorem atotalPairSlot_pair {m fk p : Nat} (heven : m % 2 = 0) (hp : p < m / 2) :
    let a := if fk = 0 then p * 2 else p * 2 + 1
    let b := if fk = 0 then p * 2 + 1 else if p * 2 + 2 = m then 0 else p * 2 + 2
    a < m ∧ b < m ∧ a ≠ b ∧ atotalPairSlot m fk a = b ∧ atotalPairSlot m fk b = a ∧
    atotalShellPairIdx m fk a = p ∧ atotalShellPairIdx m fk b = p := by
  by_cases h0 : fk = 0
  · subst h0; dsimp only [atotalPairSlot, atotalShellPairIdx]
    simp only [↓reduceIte, beq_self_eq_true]
    have h1 : (p * 2) % 2 = 0 := by omega
    have h2 : (p * 2 + 1) % 2 ≠ 0 := by omega
    simp only [h1, beq_self_eq_true, beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, by omega, by omega, trivial, by omega, by omega, by omega⟩
  · dsimp only [atotalPairSlot, atotalShellPairIdx]
    simp only [h0, beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hlast : p * 2 + 2 = m
    · simp only [hlast, ↓reduceIte, beq_self_eq_true]
      simp only [beq_eq_false_iff_ne.mpr (by omega : p * 2 + 1 ≠ 0), Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, by omega, by omega, trivial, by omega, by omega, by omega⟩
    · simp only [hlast, ↓reduceIte,
        beq_eq_false_iff_ne.mpr (by omega : p * 2 + 1 ≠ 0),
        beq_eq_false_iff_ne.mpr (by omega : p * 2 + 1 + 1 ≠ m),
        show (p * 2 + 1) % 2 = 1 by omega, beq_self_eq_true,
        beq_eq_false_iff_ne.mpr (by omega : p * 2 + 2 ≠ 0),
        beq_eq_false_iff_ne.mpr (by omega : p * 2 + 2 + 1 ≠ m),
        beq_eq_false_iff_ne.mpr (by omega : (p * 2 + 2) % 2 ≠ 1), Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, by omega, by omega, trivial, by omega, by omega, by omega⟩

public theorem atotalDecomposeAllPinches_take_step (cells : List AtotalCadCell3Model)
    (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel) (b : Nat)
    (hb : b < branches.length) :
    atotalDecomposeAllPinches cells (branches.take (b + 1)) sectors =
      atotalDecomposeAllPinches cells (branches.take b) sectors ++
      atotalDecomposeBranchPinch cells sectors
        (branches[b]'hb).sectorFirst (branches[b]'hb).sectorDeg := by
  unfold atotalDecomposeAllPinches
  rw [List.take_succ_eq_append_getElem hb, List.flatMap_append, List.flatMap_singleton]

public theorem atotalVertIncPrefix_step (verts : List AtotalVertStarModel) (v : Nat)
    (hv : v < verts.length) :
    atotalVertIncPrefix verts (v + 1) = atotalVertIncPrefix verts v + (verts[v]'hv).incCount := by
  rw [atotalVertIncPrefix, List.getElem?_eq_getElem hv]

public theorem atotalBranchSurviving_firstKb_snoc
    (prev : List (Nat × AtotalJetSectorModel × Nat × Nat))
    (e : Nat × AtotalJetSectorModel × Nat × Nat) :
    (match (prev ++ [e])[0]? with | some (_, _, kb, _) => kb | none => 0) =
      if prev.length = 0 then e.2.2.1
      else match prev[0]? with | some (_, _, kb, _) => kb | none => 0 := by cases prev <;> rfl

public theorem atotalBranchSurviving_le (cells : List AtotalCadCell3Model)
    (sectors : List AtotalJetSectorModel) (sf k : Nat) :
    (atotalBranchSurviving cells sectors sf k).length ≤ k := by
  induction k with
  | zero => simp [atotalBranchSurviving]
  | succ _ ih => unfold atotalBranchSurviving; dsimp only; split <;> (try simp) <;> omega

public theorem atotalShellPairIdx_lt_half {m fk q : Nat} (heven : m % 2 = 0) (hq : q < m) :
    atotalShellPairIdx m fk q < m / 2 := by
  unfold atotalShellPairIdx; split
  · omega
  · split <;> omega

public theorem atotalShellPairIdx_eq_pair {m fk p q : Nat} (heven : m % 2 = 0)
    (hp : p < m / 2) (hq : q < m) (heq : atotalShellPairIdx m fk q = p) :
    q = (if fk = 0 then p * 2 else p * 2 + 1) ∨
    q = (if fk = 0 then p * 2 + 1 else if p * 2 + 2 = m then 0 else p * 2 + 2) := by
  unfold atotalShellPairIdx at heq; by_cases h0 : fk = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte] at heq ⊢; omega
  · simp only [h0, beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte] at heq ⊢
    by_cases hq0 : q = 0
    · simp only [hq0, beq_self_eq_true, ↓reduceIte] at heq; right; split <;> omega
    · simp only [beq_eq_false_iff_ne.mpr hq0, Bool.false_eq_true, ↓reduceIte] at heq
      split <;> omega

public theorem atotalDecomposeBranchPinch_getElem (cells : List AtotalCadCell3Model)
    (sectors : List AtotalJetSectorModel) (sf sd q : Nat)
    (hq : q < (atotalDecomposeBranchPinch cells sectors sf sd).length) :
    let surv := atotalBranchSurviving cells sectors sf sd
    let m := surv.length
    let fk := match surv[0]? with | some (_, _, kb, _) => kb | none => 0
    let (idx, s, kb, _) := surv.getD q (0, default, 0, 0)
    let tw := atotalPairSlot m fk q
    let (twIdx, _, _, _) := surv.getD tw (0, default, 0, 0)
    (atotalDecomposeBranchPinch cells sectors sf sd)[q]'hq =
      { branchId := s.branchId, slotIdx := q, sectorIdx := idx, faceId := s.faceId,
        twinSlot := tw, twinSec := twIdx, shellPair := atotalShellPairIdx m fk q,
        orient := if kb == 1 then 1 else -1 } := by
  simp only [atotalDecomposeBranchPinch, List.getElem_map, List.getElem_range]; rfl

public theorem atotalBranchSurviving_mono (cells : List AtotalCadCell3Model)
    (sectors : List AtotalJetSectorModel) (sf : Nat) {a b : Nat} (hab : a ≤ b) :
    (atotalBranchSurviving cells sectors sf a).length ≤
      (atotalBranchSurviving cells sectors sf b).length := by
  induction b with
  | zero => exact Nat.le_zero.mp hab ▸ Nat.le_refl _
  | succ n ih =>
      by_cases h : a = n + 1
      · subst h; exact Nat.le_refl _
      · have hle := ih (by omega); rw [atotalBranchSurviving]; dsimp only
        split <;> (try simp) <;> omega

public theorem atotalBranchSurviving_idx_lt (cells : List AtotalCadCell3Model)
    (sectors : List AtotalJetSectorModel) (sf k q : Nat)
    (hq : q < (atotalBranchSurviving cells sectors sf k).length) :
    ((atotalBranchSurviving cells sectors sf k).getD q (0, default, 0, 0)).1 < sf + k := by
  induction k with
  | zero => simp [atotalBranchSurviving] at hq
  | succ n ih =>
      simp only [atotalBranchSurviving] at hq ⊢
      by_cases hne : (((cells.getD (sectors.getD (sf + n) default).cellBelow default).keep3d !=
          (cells.getD (sectors.getD (sf + n) default).cellAbove default).keep3d) = true)
      · simp only [hne, ↓reduceIte] at hq ⊢
        by_cases hqn : q < (atotalBranchSurviving cells sectors sf n).length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hqn]
          have := ih hqn; rw [List.getD_eq_getElem?_getD] at this; omega
        · have hqe : q = (atotalBranchSurviving cells sectors sf n).length := by simp at hq; omega
          subst hqe; rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          simp only [List.getElem?_cons_zero, Option.getD_some]; omega
      · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hq ⊢; have := ih hq; omega

/-! ## 6. 100% `#assert_std3` Guard on Every Public Declaration -/

#assert_std3 atotalBranchSurviving_firstKb_snoc
#assert_std3 atotalBranchSurviving_le
#assert_std3 atotalShellPairIdx_lt_half
#assert_std3 atotalShellPairIdx_eq_pair
#assert_std3 atotalDecomposeBranchPinch_getElem
#assert_std3 atotalBranchSurviving_mono
#assert_std3 atotalBranchSurviving_idx_lt
#assert_std3 atotalClassifyCell_keep3d_le1
#assert_std3 atotalClassifyOpenCells_prefix_step
#assert_std3 atotalPropagateClosure_take_step
#assert_std3 atotalExtractRegBoundaryAux_append
#assert_std3 atotalExtractRegBoundary_take_step
#assert_std3 atotalExtractRegBoundary_prefix_le
#assert_std3 atotalBranchSecPrefix_step
#assert_std3 atotalSortAllBranchesAux_append
#assert_std3 atotalSortAllBranchesAux_none_of_elem_none
#assert_std3 atotalDecomposeBranchPinch_len
#assert_std3 atotalPairSlot_pair
#assert_std3 atotalDecomposeAllPinches_take_step
#assert_std3 atotalVertIncPrefix_step
#assert_std3 atotalCadWf_cell_fields
#assert_std3 atotalJetLt_cross_in_i64
#assert_std3 atotalJetLt_irrefl
#assert_std3 atotalJetLt_asymm
#assert_std3 atotalJetLt_trans
#assert_std3 atotalJetLt_total_or_same_jet
#assert_std3 atotal_jet_lt_strict_order
#assert_std3 atotal_jet_lt_generalizes_qssi
#assert_std3 atotal_jet_order_higher_separates
#assert_std3 atotal_sort_jet_sectors_sorted_perm
#assert_std3 atotal_sort_jet_sectors_total
#assert_std3 atotalPropagateClosure_len
#assert_std3 atotalRegularizeBool3D_len
#assert_std3 atotal_regularize_open_cell_keep
#assert_std3 atotal_regularize_low_cell_closure
#assert_std3 atotal_regularize_unbounded_outside
#assert_std3 atotal_regularize_kills_zero_measure_artifacts
#assert_std3 atotal_extract_boundary_flux_cancel
#assert_std3 atotalExtractRegBoundary_len_le
#assert_std3 atotal_branch_even_parity
#assert_std3 atotal_pinch_twins_involution
#assert_std3 atotal_triple_vertex_star_balanced
#assert_std3 analyticTotal_conditional_totality_set3

end LeanQbe.T.Examples.BRep.Proofs
