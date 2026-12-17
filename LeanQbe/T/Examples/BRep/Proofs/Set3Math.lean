/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Geom
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind.Ring.Field
import Init.Grind.Ordered.Ring
import Init.Grind.Ordered.Field

/-!
# Point-Set Regularized Solid Semantics & Rational Bézier Geometry (`BRep/Proofs/Set3Math.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) foundational geometry & point-set topology over `CReal³`:
* `dense_agreement_uniqueness`: upgrades off-boundary Boolean agreement (`∀ p, ¬ K p → (S p ↔ T p)`)
  for regular closed solids `S, T` and closed empty-interior `K` to literal equality `SetEq3 S T`.
* Regularization, closure, rational box (`Box3Rat`) disjointness & union soundness.
* `bezier_convex_hull_sound`: full binomial partition-of-unity proof that every positive-weight
  rational Bézier patch of arbitrary bidegree `(degU, degV)` lies in the AABB of its control net.
* `stereoArc90_on_circle`: pure-`ℚ` stereographic `(1, 1, 2)` quadratic rational Bézier arc lies
  exactly on `x² + y² = r²` with strictly positive denominator `W(t) = 1 + t² > 0`.
* Disjoint regularized CSG Boolean identities (`RegUnion`, `RegInter`, `RegDiff`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Proofs.CRealBridgeKit (at_exists_min_pos)

namespace Set3MathKit

open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Proofs.CRealBridgeKit

public theorem at_closure_mono {S T : Set3} (hsub : ∀ p, S p → T p) {p : Pt3}
    (h : Closure S p) : Closure T p :=
  fun r hr => let ⟨q, hq, hSq⟩ := h r hr; ⟨q, hq, hsub q hSq⟩
public theorem at_interior_idemp {S : Set3} {p : Pt3} (h : Interior S p) :
    Interior (Interior S) p :=
  let ⟨r, hr, hb⟩ := h
  ⟨r, hr, fun _ hq => let ⟨δ, hδ, hs⟩ := at_ball_sub_ball hr hq
    ⟨δ, hδ, fun z hz => hb z (hs z hz)⟩⟩
public theorem at_interior_mono {S T : Set3} (hsub : ∀ p, S p → T p) {p : Pt3}
    (h : Interior S p) : Interior T p :=
  let ⟨r, hr, hb⟩ := h; ⟨r, hr, fun q hq => hsub q (hb q hq)⟩
public theorem at_interior_subset {S : Set3} {p : Pt3} (h : Interior S p) : S p :=
  let ⟨_, hr, hsub⟩ := h; hsub p (at_ball_self hr)
public theorem at_isClosed3_closure (S : Set3) : IsClosed3 (Closure S) := fun _ hp _ hr =>
  let hr2 := at_half_pos hr; let ⟨_, hq, hCq⟩ := hp _ hr2; let ⟨z, hz, hSz⟩ := hCq _ hr2
  ⟨z, at_ball_triangle_half hr hq hz, hSz⟩
public theorem at_not_closure_iff {K : Set3} {p : Pt3} :
    ¬ Closure K p ↔ ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3, Ball p r q → ¬ K q :=
  ⟨fun hnc => Classical.byContradiction fun hno => hnc fun r hr => Classical.byContradiction
    fun hnone => hno ⟨r, hr, fun q hq hKq => hnone ⟨q, hq, hKq⟩⟩,
   fun ⟨r, hr, hout⟩ hc => let ⟨q, hq, hKq⟩ := hc r hr; hout q hq hKq⟩
public theorem at_subset_closure {S : Set3} {p : Pt3} (h : S p) : Closure S p :=
  fun _ hr => ⟨p, at_ball_self hr, h⟩
public theorem isRegularClosed_empty_loc : IsRegularClosed (fun _ => False) := by
  intro p; constructor
  · intro h; exact False.elim h
  · intro h
    rcases h 1 cReal_zero_lt_one with ⟨q, _, ⟨δ, hδ, hsub⟩⟩
    exact hsub q (by have := creal_mul_pos hδ hδ; unfold Ball distSq; grind)
public theorem isRegularClosed_union_loc {A B : Set3}
    (hA : IsRegularClosed A) (hB : IsRegularClosed B) :
    IsRegularClosed (fun p => A p ∨ B p) := by
  intro p
  have hC : IsClosed3 A ∧ IsClosed3 B := by
    have mkClosed : ∀ {S : Set3}, IsRegularClosed S → IsClosed3 S := fun hS q hq => by
      apply (hS q).mpr; intro r hr
      rcases hq (r / (2 : CReal)) (by grind) with ⟨y, hqy, hy⟩
      rcases (hS y).mp hy (r / (2 : CReal)) (by grind) with ⟨z, hyz, hz⟩
      refine ⟨z, ?_, hz⟩
      unfold Ball distSq at hqy hyz ⊢
      have := CReal.sq_nonneg ((q.1 - y.1) - (y.1 - z.1))
      have := CReal.sq_nonneg ((q.2.1 - y.2.1) - (y.2.1 - z.2.1))
      have := CReal.sq_nonneg ((q.2.2 - y.2.2) - (y.2.2 - z.2.2)); grind
    exact ⟨mkClosed hA, mkClosed hB⟩
  constructor
  · intro hp r hr
    rcases hp with hpa | hpb
    · rcases (hA p).mp hpa r hr with ⟨q, hball, hq⟩
      exact ⟨q, hball, by
        rcases hq with ⟨δ, hδ, hsub⟩; exact ⟨δ, hδ, fun z hz => Or.inl (hsub z hz)⟩⟩
    · rcases (hB p).mp hpb r hr with ⟨q, hball, hq⟩
      exact ⟨q, hball, by
        rcases hq with ⟨δ, hδ, hsub⟩; exact ⟨δ, hδ, fun z hz => Or.inr (hsub z hz)⟩⟩
  · intro hreg
    apply Classical.byContradiction; intro hnot
    have hna : ¬ A p := fun ha => hnot (Or.inl ha)
    have hnb : ¬ B p := fun hb => hnot (Or.inr hb)
    have hca : ¬ Closure A p := fun hc => hna (hC.1 p hc)
    have hcb : ¬ Closure B p := fun hc => hnb (hC.2 p hc)
    have ⟨ra, hra, hmissA⟩ : ∃ ra : CReal, (0 : CReal) < ra ∧ ∀ q, Ball p ra q → ¬ A q := by
      apply Classical.byContradiction; intro h; apply hca; intro r hr
      apply Classical.byContradiction; intro h2; apply h
      exact ⟨r, hr, fun q hq ha => h2 ⟨q, hq, ha⟩⟩
    have ⟨rb, hrb, hmissB⟩ : ∃ rb : CReal, (0 : CReal) < rb ∧ ∀ q, Ball p rb q → ¬ B q := by
      apply Classical.byContradiction; intro h; apply hcb; intro r hr
      apply Classical.byContradiction; intro h2; apply h
      exact ⟨r, hr, fun q hq hb => h2 ⟨q, hq, hb⟩⟩
    have hPick : ∃ r : CReal, (0 : CReal) < r ∧ r ≤ ra ∧ r ≤ rb := by
      rcases CReal.le_total ra rb with hle | hle
      · exact ⟨ra, hra, CReal.le_refl ra, hle⟩
      · exact ⟨rb, hrb, hle, CReal.le_refl rb⟩
    rcases hPick with ⟨r, hrPos, hrLeA, hrLeB⟩
    rcases hreg r hrPos with ⟨q, hball, hqInt⟩
    rcases hqInt with ⟨δ, hδ, hsub⟩
    have hqAB : A q ∨ B q := hsub q (by
      have hsq := creal_mul_pos hδ hδ; unfold Ball distSq; grind)
    have hballA : Ball p ra q := by
      unfold Ball at hball ⊢
      have := CReal.mul_le_mul_of_nonneg_left hrLeA hrPos.1
      have := CReal.mul_le_mul_of_nonneg_right hrLeA (CReal.le_trans hrPos.1 hrLeA); grind
    have hballB : Ball p rb q := by
      unfold Ball at hball ⊢
      have := CReal.mul_le_mul_of_nonneg_left hrLeB hrPos.1
      have := CReal.mul_le_mul_of_nonneg_right hrLeB (CReal.le_trans hrPos.1 hrLeB); grind
    rcases hqAB with hqa | hqb
    · exact hmissA q hballA hqa
    · exact hmissB q hballB hqb
public theorem rs_isClosed3_of_isRegularClosed {S : Set3} (hS : IsRegularClosed S) : IsClosed3 S :=
  fun p hp => (hS p).mpr (at_isClosed3_closure (Interior S) p
    (fun r hr => let ⟨q, hq, hSq⟩ := hp r hr; ⟨q, hq, (hS q).mp hSq⟩))
public theorem at_dense_agreement_imp {S T K : Set3}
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
public theorem emptyInterior3_union_closed_bsp {K1 K2 : Set3}
    (hK1c : IsClosed3 K1) (hK1e : EmptyInterior3 K1) (hK2e : EmptyInterior3 K2) :
    EmptyInterior3 (fun p => K1 p ∨ K2 p) := by
  intro p ⟨r, hr, hball⟩
  have hex : ∃ q : Pt3, Ball p r q ∧ ¬ K1 q := by
    apply Classical.byContradiction; intro hall; apply hK1e p
    exact ⟨r, hr, fun q hq => Classical.byContradiction fun hn => hall ⟨q, hq, hn⟩⟩
  obtain ⟨q, hq, hnK1q⟩ := hex
  obtain ⟨δ1, hδ1, hout1⟩ := at_not_closure_iff.mp (fun hcl => hnK1q (hK1c q hcl))
  obtain ⟨δ2, hδ2, hsub2⟩ := at_ball_sub_ball hr hq
  obtain ⟨δ, hδ, hl1, hl2⟩ := at_exists_min_pos hδ1 hδ2
  apply hK2e q
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have h12 := hball w (hsub2 w (at_ball_mono hδ.1 hl2 hw))
  have hn1 := hout1 w (at_ball_mono hδ.1 hl1 hw)
  exact h12.elim (fun hk1 => absurd hk1 hn1) id
public theorem isClosed3_union_bsp {S T : Set3} (hS : IsClosed3 S) (hT : IsClosed3 T) :
    IsClosed3 (fun p => S p ∨ T p) := by
  intro p hcl
  apply Classical.byContradiction; intro hn
  obtain ⟨r1, hr1, h1⟩ := at_not_closure_iff.mp (fun h => hn (Or.inl (hS p h)))
  obtain ⟨r2, hr2, h2⟩ := at_not_closure_iff.mp (fun h => hn (Or.inr (hT p h)))
  obtain ⟨r, hr, hl1, hl2⟩ := at_exists_min_pos hr1 hr2
  obtain ⟨q, hq, hSTq⟩ := hcl r hr
  rcases hSTq with hSq | hTq
  · exact h1 q (at_ball_mono hr.1 hl1 hq) hSq
  · exact h2 q (at_ball_mono hr.1 hl2 hq) hTq
public theorem at_isRegularClosed_regularize (S : Set3) : IsRegularClosed (Regularize S) :=
  fun p => ⟨fun hp => at_closure_mono (fun _ hq =>
      at_interior_mono (fun _ hz => at_subset_closure hz) (at_interior_idemp hq)) hp,
    fun hp => at_isClosed3_closure (Interior S) p
      (at_closure_mono (fun _ => at_interior_subset) hp)⟩
public theorem mem_iff_interior_off_boundary {S : Set3} {p : Pt3} (hnb : ¬ Boundary S p) :
    S p ↔ Interior S p := by
  constructor
  · intro hSp
    obtain ⟨r, hr, hb⟩ := at_not_closure_iff.mp (fun h => hnb ⟨at_subset_closure hSp, h⟩)
    exact ⟨r, hr, fun q hq => Classical.byContradiction (hb q hq)⟩
  · exact at_interior_subset
public theorem at_dense_agreement_uniqueness {S T K : Set3}
    (hS : IsRegularClosed S) (hT : IsRegularClosed T)
    (hKclosed : IsClosed3 K) (hKemp : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3, ¬ K p → (S p ↔ T p)) :
    SetEq3 S T := fun p =>
  ⟨at_dense_agreement_imp hS hT hKclosed hKemp (fun q hq h => (hAgree q hq).mp h) p,
   at_dense_agreement_imp hT hS hKclosed hKemp (fun q hq h => (hAgree q hq).mpr h) p⟩
public theorem isRegularClosed_regOp_bsp (op : BoolOp) (S_A S_B : Set3) :
    IsRegularClosed (RegOp op S_A S_B) := by
  cases op <;> exact at_isRegularClosed_regularize _

end Set3MathKit

open LeanQbe.T.Examples.BRep.Proofs.Set3MathKit (at_closure_mono at_dense_agreement_imp
  at_interior_mono at_interior_subset at_not_closure_iff at_subset_closure)

/-! ## 1. Set Equality, Interior, Closure, & Regular-Closed Infrastructure -/

public theorem setEq3_refl (S : Set3) : SetEq3 S S :=
  fun _ => Iff.rfl

public theorem setEq3_symm {S T : Set3} (h : SetEq3 S T) : SetEq3 T S :=
  fun p => (h p).symm

public theorem setEq3_trans {R S T : Set3} (h1 : SetEq3 R S) (h2 : SetEq3 S T) : SetEq3 R T :=
  fun p => (h1 p).trans (h2 p)

public theorem interior_congr {S T : Set3} (h : SetEq3 S T) : SetEq3 (Interior S) (Interior T) := by
  intro p
  constructor
  · rintro ⟨r, hr, hsub⟩
    exact ⟨r, hr, fun q hq => (h q).mp (hsub q hq)⟩
  · rintro ⟨r, hr, hsub⟩
    exact ⟨r, hr, fun q hq => (h q).mpr (hsub q hq)⟩

public theorem closure_congr {S T : Set3} (h : SetEq3 S T) : SetEq3 (Closure S) (Closure T) := by
  intro p
  constructor
  · intro hp r hr
    obtain ⟨q, hq, hSq⟩ := hp r hr
    exact ⟨q, hq, (h q).mp hSq⟩
  · intro hp r hr
    obtain ⟨q, hq, hTq⟩ := hp r hr
    exact ⟨q, hq, (h q).mpr hTq⟩

public theorem regularize_congr {S T : Set3} (h : SetEq3 S T) :
    SetEq3 (Regularize S) (Regularize T) :=
  closure_congr (interior_congr h)

public theorem isRegularClosed_of_eq {S T : Set3} (heq : SetEq3 S T) (hS : IsRegularClosed S) :
    IsRegularClosed T := by
  intro p
  exact (heq p).symm.trans ((hS p).trans (regularize_congr heq p))

public theorem isClosed3_closure (S : Set3) : IsClosed3 (Closure S) := by
  intro p hp r hr
  have hr2 : (0 : CReal) < r / (2 : CReal) := cReal_half_pos hr
  obtain ⟨q, hq, hCq⟩ := hp (r / (2 : CReal)) hr2
  obtain ⟨z, hz, hSz⟩ := hCq (r / (2 : CReal)) hr2
  exact ⟨z, cReal_ball_triangle_half hr hq hz, hSz⟩

public theorem isClosed3_of_isRegularClosed {S : Set3} (hS : IsRegularClosed S) : IsClosed3 S := by
  intro p hp
  have hcl : Closure (Closure (Interior S)) p :=
    at_closure_mono (fun q hq => (hS q).mp hq) hp
  exact (hS p).mpr (isClosed3_closure (Interior S) p hcl)

public theorem isClosed3_union {S T : Set3} (hS : IsClosed3 S) (hT : IsClosed3 T) :
    IsClosed3 (fun p => S p ∨ T p) := by
  intro p hcl
  apply Classical.byContradiction
  intro hneither
  have hnS : ¬ S p := fun h => hneither (Or.inl h)
  have hnT : ¬ T p := fun h => hneither (Or.inr h)
  obtain ⟨r1, hr1, h1⟩ := at_not_closure_iff.mp (fun h => hnS (hS p h))
  obtain ⟨r2, hr2, h2⟩ := at_not_closure_iff.mp (fun h => hnT (hT p h))
  obtain ⟨r, hrpos, hr_le1, hr_le2⟩ := at_exists_min_pos hr1 hr2
  obtain ⟨q, hq, hSTq⟩ := hcl r hrpos
  rcases hSTq with hSq | hTq
  · exact h1 q (cReal_ball_mono hrpos.1 hr_le1 hq) hSq
  · exact h2 q (cReal_ball_mono hrpos.1 hr_le2 hq) hTq

/-! ## 2. Crown-Jewel Uniqueness Lemma: `dense_agreement_uniqueness` -/

/-- **Dense-Agreement Uniqueness**: Two regular closed solids that agree outside a closed
empty-interior boundary set `K` are literally equal at every point of `ℝ³`. -/
public theorem dense_agreement_uniqueness {S T K : Set3}
    (hS : IsRegularClosed S) (hT : IsRegularClosed T)
    (hKclosed : IsClosed3 K) (hKemp : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3, ¬ K p → (S p ↔ T p)) :
    SetEq3 S T := fun p =>
  ⟨at_dense_agreement_imp hS hT hKclosed hKemp (fun q hq h => (hAgree q hq).mp h) p,
   at_dense_agreement_imp hT hS hKclosed hKemp (fun q hq h => (hAgree q hq).mpr h) p⟩

/-! ## 3. Rational Axis-Aligned Box (`Box3Rat`) Disjointness & Union Soundness -/

public theorem box3_disjoint_of_overlaps_false (a b : Box3Rat)
    (h : Box3Rat.overlaps a b = false) :
    SetDisjoint3 (BoxSet3 a) (BoxSet3 b) := by
  intro p hpa hpb
  unfold Box3Rat.overlaps at h
  rw [decide_eq_false_iff_not] at h
  unfold BoxSet3 InBox3 at hpa hpb
  apply h
  exact ⟨(CReal.ofRat_le_iff _ _).mp (CReal.le_trans hpa.1 hpb.2.1),
         (CReal.ofRat_le_iff _ _).mp (CReal.le_trans hpb.1 hpa.2.1),
         (CReal.ofRat_le_iff _ _).mp (CReal.le_trans hpa.2.2.1 hpb.2.2.2.1),
         (CReal.ofRat_le_iff _ _).mp (CReal.le_trans hpb.2.2.1 hpa.2.2.2.1),
         (CReal.ofRat_le_iff _ _).mp (CReal.le_trans hpa.2.2.2.2.1 hpb.2.2.2.2.2),
         (CReal.ofRat_le_iff _ _).mp (CReal.le_trans hpb.2.2.2.2.1 hpa.2.2.2.2.2)⟩

public theorem box3_union_left (a b : Box3Rat) {p : Pt3} (hp : InBox3 p a) :
    InBox3 p (Box3Rat.union a b) := by
  unfold InBox3 at hp ⊢
  unfold Box3Rat.union
  refine ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by grind)) hp.1,
          CReal.le_trans hp.2.1 ((CReal.ofRat_le_iff _ _).mpr (by grind)),
          CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by grind)) hp.2.2.1,
          CReal.le_trans hp.2.2.2.1 ((CReal.ofRat_le_iff _ _).mpr (by grind)),
          CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by grind)) hp.2.2.2.2.1,
          CReal.le_trans hp.2.2.2.2.2 ((CReal.ofRat_le_iff _ _).mpr (by grind))⟩

public theorem box3_union_right (a b : Box3Rat) {p : Pt3} (hp : InBox3 p b) :
    InBox3 p (Box3Rat.union a b) := by
  unfold InBox3 at hp ⊢
  unfold Box3Rat.union
  refine ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by grind)) hp.1,
          CReal.le_trans hp.2.1 ((CReal.ofRat_le_iff _ _).mpr (by grind)),
          CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by grind)) hp.2.2.1,
          CReal.le_trans hp.2.2.2.1 ((CReal.ofRat_le_iff _ _).mpr (by grind)),
          CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by grind)) hp.2.2.2.2.1,
          CReal.le_trans hp.2.2.2.2.2 ((CReal.ofRat_le_iff _ _).mpr (by grind))⟩

public theorem box3_union_wf {a b : Box3Rat} (ha : a.Wf) (hb : b.Wf) :
    (Box3Rat.union a b).Wf := by
  unfold Box3Rat.Wf at ha hb ⊢
  unfold Box3Rat.union
  grind

/-! ## 4. Positive-Weight Rational Bézier Convex Hull & Stereographic Circle Arc -/

private theorem cPow_nonneg {x : CReal} (hx : (0 : CReal) ≤ x) : ∀ n : Nat, (0 : CReal) ≤ cPow x n
  | 0 => CReal.zero_lt_one.1
  | n + 1 => CReal.mul_nonneg hx (cPow_nonneg hx n)

private theorem cPow_one : ∀ n : Nat, cPow (1 : CReal) n = 1
  | 0 => rfl
  | n + 1 => by simp only [cPow, cPow_one n, CReal.one_mul]

private theorem binomNat_eq_zero_of_lt : ∀ n k : Nat, n < k → binomNat n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [binomNat]
    rw [binomNat_eq_zero_of_lt n k (by omega), binomNat_eq_zero_of_lt n (k + 1) (by omega)]

private theorem sumUpTo_congr {f g : Nat → CReal} {n : Nat} (h : ∀ i, i ≤ n → f i = g i) :
    sumUpTo f n = sumUpTo g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih (fun i hi => h i (by omega)), h (k + 1) (Nat.le_refl _)]

private theorem sumUpTo_le {f g : Nat → CReal} {n : Nat} (h : ∀ i, i ≤ n → f i ≤ g i) :
    sumUpTo f n ≤ sumUpTo g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumUpTo]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h (k + 1) (Nat.le_refl _)
    grind

private theorem sumUpTo_nonneg {f : Nat → CReal} {n : Nat} (h : ∀ i, i ≤ n → (0 : CReal) ≤ f i) :
    (0 : CReal) ≤ sumUpTo f n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumUpTo]
    exact CReal.add_nonneg (ih (fun i hi => h i (by omega))) (h (k + 1) (Nat.le_refl _))

private theorem sumUpTo_pos_of_exists {f : Nat → CReal} {n : Nat}
    (hnn : ∀ i, i ≤ n → (0 : CReal) ≤ f i)
    (hpos : ∃ i, i ≤ n ∧ (0 : CReal) < f i) :
    (0 : CReal) < sumUpTo f n := by
  induction n with
  | zero =>
    obtain ⟨i, hi, hfi⟩ := hpos
    have : i = 0 := by omega
    subst this; exact hfi
  | succ k ih =>
    simp only [sumUpTo]
    obtain ⟨i, hi, hfi⟩ := hpos
    by_cases hik : i ≤ k
    · have h1 := ih (fun j hj => hnn j (by omega)) ⟨i, hik, hfi⟩
      have h2 := hnn (k + 1) (Nat.le_refl _)
      grind
    · have : i = k + 1 := by omega
      subst this
      have h1 := sumUpTo_nonneg (n := k) (fun j hj => hnn j (by omega))
      grind

private theorem ofRat_intOfNat (k : Nat) :
    CReal.ofRat (Int.ofNat k) = (k : CReal) := by
  change CReal.ofRat ((k : Int) : Rat) = CReal.ofRat (k : Rat)
  rw [Rat.intCast_natCast]

private theorem sumUpTo_nonpos {f : Nat → CReal} {n : Nat} (h : ∀ i, i ≤ n → f i ≤ 0) :
    sumUpTo f n ≤ 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumUpTo]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h (k + 1) (Nat.le_refl _)
    grind

private theorem sumUpTo_exists_pos {f : Nat → CReal} {n : Nat}
    (hpos : (0 : CReal) < sumUpTo f n) :
    ∃ i, i ≤ n ∧ (0 : CReal) < f i := by
  apply Classical.byContradiction
  intro hno
  have hle0 : sumUpTo f n ≤ 0 :=
    sumUpTo_nonpos fun i hi => by
      have : ¬ (0 : CReal) < f i := fun h => hno ⟨i, hi, h⟩
      grind
  grind

private theorem sumUpTo_mul_left (c : CReal) (f : Nat → CReal) :
    ∀ n : Nat, sumUpTo (fun i => c * f i) n = c * sumUpTo f n
  | 0 => rfl
  | n + 1 => by simp only [sumUpTo, sumUpTo_mul_left c f n, CReal.mul_add]

private theorem sumUpTo_mul_right (f : Nat → CReal) (c : CReal) :
    ∀ n : Nat, sumUpTo (fun i => f i * c) n = sumUpTo f n * c
  | 0 => rfl
  | n + 1 => by simp only [sumUpTo, sumUpTo_mul_right f c n, CReal.add_mul]

private theorem sumUpTo_shift_split (f g : Nat → CReal) :
    ∀ k : Nat,
      sumUpTo (fun i => match i with | 0 => g 0 | j + 1 => f j + g (j + 1)) (k + 1) =
        sumUpTo f k + sumUpTo g (k + 1)
  | 0 => by simp only [sumUpTo]; grind
  | k + 1 => by
    conv => lhs; unfold sumUpTo
    rw [sumUpTo_shift_split f g k]
    conv => rhs; arg 1; unfold sumUpTo
    conv => rhs; arg 2; unfold sumUpTo
    grind

private theorem binomial_sumUpTo (a b : CReal) :
    ∀ n : Nat,
      sumUpTo (fun i => CReal.ofRat (Int.ofNat (binomNat n i)) * cPow a i * cPow b (n - i)) n =
        cPow (a + b) n
  | 0 => by
    simp only [sumUpTo, binomNat, cPow, Nat.sub_zero, ofRat_intOfNat]
    change (1 : CReal) * 1 * 1 = 1
    grind
  | n + 1 => by
    let B : Nat → CReal :=
      fun i => CReal.ofRat (Int.ofNat (binomNat n i)) * cPow a i * cPow b (n - i)
    have hstep :
        sumUpTo
          (fun i => CReal.ofRat (Int.ofNat (binomNat (n + 1) i)) * cPow a i * cPow b (n + 1 - i))
          (n + 1) =
        sumUpTo
          (fun i => match i with | 0 => b * B 0 | j + 1 => a * B j + b * B (j + 1))
          (n + 1) := by
      apply sumUpTo_congr
      intro i hi
      cases i with
      | zero =>
        simp only [binomNat, cPow, B, Nat.sub_zero, ofRat_intOfNat]
        grind
      | succ j =>
        simp only [binomNat, cPow, B]
        by_cases hjn : j < n
        · have hsub1 : n + 1 - (j + 1) = n - j := by omega
          have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
          rw [hsub1]
          have hpow : cPow b (n - j) = b * cPow b (n - (j + 1)) := by
            rw [hsub2]; rfl
          have hcast :
              CReal.ofRat (Int.ofNat (binomNat n j + binomNat n (j + 1))) =
                CReal.ofRat (Int.ofNat (binomNat n j)) +
                  CReal.ofRat (Int.ofNat (binomNat n (j + 1))) := by
            rw [ofRat_intOfNat, ofRat_intOfNat, ofRat_intOfNat]
            change CReal.ofRat ((binomNat n j + binomNat n (j + 1) : Nat) : Rat) = _
            rw [Rat.natCast_add, CReal.ofRat_add]; rfl
          rw [hcast]
          calc
            (CReal.ofRat (Int.ofNat (binomNat n j)) +
                CReal.ofRat (Int.ofNat (binomNat n (j + 1)))) *
                (a * cPow a j) * cPow b (n - j)
                = a * (CReal.ofRat (Int.ofNat (binomNat n j)) * cPow a j * cPow b (n - j)) +
                  CReal.ofRat (Int.ofNat (binomNat n (j + 1))) * (a * cPow a j) *
                    (b * cPow b (n - (j + 1))) := by
                  conv => lhs; rw [CReal.add_mul, CReal.add_mul]; rhs; rw [hpow]
                  grind
            _ = a * (CReal.ofRat (Int.ofNat (binomNat n j)) * cPow a j * cPow b (n - j)) +
                b * (CReal.ofRat (Int.ofNat (binomNat n (j + 1))) * (a * cPow a j) *
                  cPow b (n - (j + 1))) := by grind
        · have hjeq : j = n := by omega
          rw [hjeq]
          have hz : binomNat n (n + 1) = 0 := binomNat_eq_zero_of_lt n (n + 1) (by omega)
          rw [hz, Nat.add_zero, Nat.sub_self, Nat.sub_self]
          simp only [cPow, ofRat_intOfNat]
          grind
    rw [hstep, sumUpTo_shift_split (fun j => a * B j) (fun j => b * B j) n]
    have hgn1 : b * B (n + 1) = 0 := by
      dsimp only [B]
      rw [binomNat_eq_zero_of_lt n (n + 1) (by omega), ofRat_intOfNat]
      grind
    have hsumG : sumUpTo (fun j => b * B j) (n + 1) = sumUpTo (fun j => b * B j) n := by
      simp only [sumUpTo, hgn1, CReal.add_zero]
    rw [hsumG, sumUpTo_mul_left, sumUpTo_mul_left, binomial_sumUpTo a b n]
    simp only [cPow]; grind

public theorem bernstein_nonneg (n i : Nat) {t : CReal} (ht0 : (0 : CReal) ≤ t) (ht1 : t ≤ 1) :
    (0 : CReal) ≤ bernstein n i t := by
  unfold bernstein
  have hc : (0 : CReal) ≤ CReal.ofRat (Int.ofNat (binomNat n i)) :=
    (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (Int.natCast_nonneg _))
  have h1 : (0 : CReal) ≤ cPow t i := cPow_nonneg ht0 i
  have h2 : (0 : CReal) ≤ cPow ((1 : CReal) - t) (n - i) := cPow_nonneg (by grind) (n - i)
  exact CReal.mul_nonneg (CReal.mul_nonneg hc h1) h2

public theorem bernstein_partition_of_unity (n : Nat) (t : CReal) :
    sumUpTo (fun i => bernstein n i t) n = 1 := by
  have h := binomial_sumUpTo t ((1 : CReal) - t) n
  have h1 : t + ((1 : CReal) - t) = 1 := by grind
  rw [h1, cPow_one] at h
  exact h

private theorem bezier_evalDen_pos (P : RatBezierPatch) (hw : P.PosWeights)
    {u v : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    (0 : CReal) < P.evalDen u v := by
  have hpu : (0 : CReal) < sumUpTo (fun i => bernstein P.degU i u) P.degU := by
    rw [bernstein_partition_of_unity]; exact CReal.zero_lt_one
  have hpv : (0 : CReal) < sumUpTo (fun j => bernstein P.degV j v) P.degV := by
    rw [bernstein_partition_of_unity]; exact CReal.zero_lt_one
  obtain ⟨i0, hi0, hbi0⟩ := sumUpTo_exists_pos hpu
  obtain ⟨j0, hj0, hbj0⟩ := sumUpTo_exists_pos hpv
  unfold RatBezierPatch.evalDen
  apply sumUpTo_pos_of_exists
  · intro i hi
    apply sumUpTo_nonneg
    intro j hj
    exact CReal.mul_nonneg
      (CReal.mul_nonneg (bernstein_nonneg P.degU i hu0 hu1) (bernstein_nonneg P.degV j hv0 hv1))
      (hw i j hi hj).1
  · refine ⟨i0, hi0, ?_⟩
    apply sumUpTo_pos_of_exists
    · intro j hj
      exact CReal.mul_nonneg
        (CReal.mul_nonneg (bernstein_nonneg P.degU i0 hu0 hu1) (bernstein_nonneg P.degV j hv0 hv1))
        (hw i0 j hi0 hj).1
    · exact ⟨j0, hj0, cReal_mul_pos (cReal_mul_pos hbi0 hbj0) (hw i0 j0 hi0 hj0)⟩

private theorem bezier_coord_bounds (P : RatBezierPatch) (hw : P.PosWeights)
    (coord : CtrlPt4 → CReal) (lo hi : Rat)
    (hcoord : ∀ i j, i ≤ P.degU → j ≤ P.degV →
      CReal.ofRat lo ≤ coord (P.ctrl i j) ∧ coord (P.ctrl i j) ≤ CReal.ofRat hi)
    {u v : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    let d := P.evalDen u v
    let num := sumUpTo (fun i => sumUpTo (fun j =>
      bernstein P.degU i u * bernstein P.degV j v * (P.ctrl i j).w * coord (P.ctrl i j))
      P.degV) P.degU
    CReal.ofRat lo ≤ num / d ∧ num / d ≤ CReal.ofRat hi := by
  dsimp only
  have hd : (0 : CReal) < P.evalDen u v := bezier_evalDen_pos P hw hu0 hu1 hv0 hv1
  have hα : ∀ i j, i ≤ P.degU → j ≤ P.degV →
      (0 : CReal) ≤ bernstein P.degU i u * bernstein P.degV j v * (P.ctrl i j).w :=
    fun i j hi hj =>
      CReal.mul_nonneg
        (CReal.mul_nonneg (bernstein_nonneg P.degU i hu0 hu1) (bernstein_nonneg P.degV j hv0 hv1))
        (hw i j hi hj).1
  constructor
  · rw [cReal_le_div_iff hd, CReal.mul_comm]
    unfold RatBezierPatch.evalDen
    rw [← sumUpTo_mul_right]
    apply sumUpTo_le; intro i hi
    rw [← sumUpTo_mul_right]
    apply sumUpTo_le; intro j hj
    exact CReal.mul_le_mul_of_nonneg_left (hcoord i j hi hj).1 (hα i j hi hj)
  · rw [cReal_div_le_iff hd, CReal.mul_comm]
    unfold RatBezierPatch.evalDen
    rw [← sumUpTo_mul_right]
    apply sumUpTo_le; intro i hi
    rw [← sumUpTo_mul_right]
    apply sumUpTo_le; intro j hj
    exact CReal.mul_le_mul_of_nonneg_left (hcoord i j hi hj).2 (hα i j hi hj)

/-- **Rational Bézier Convex-Hull Property**: every point `P.eval u v` for `(u, v) ∈ [0, 1]²`
of a positive-weight rational Bézier patch lies inside any rational AABB containing its
control net. -/
public theorem bezier_convex_hull_sound (P : RatBezierPatch) {box : Box3Rat}
    (hw : P.PosWeights) (hb : P.CtrlInBox box)
    (u v : CReal) (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    InBox3 (P.eval u v) box := by
  have hx := bezier_coord_bounds P hw (fun c => c.x) box.xmin box.xmax
    (fun i j hi hj => ⟨(hb i j hi hj).1, (hb i j hi hj).2.1⟩) hu0 hu1 hv0 hv1
  have hy := bezier_coord_bounds P hw (fun c => c.y) box.ymin box.ymax
    (fun i j hi hj => ⟨(hb i j hi hj).2.2.1, (hb i j hi hj).2.2.2.1⟩) hu0 hu1 hv0 hv1
  have hz := bezier_coord_bounds P hw (fun c => c.z) box.zmin box.zmax
    (fun i j hi hj => ⟨(hb i j hi hj).2.2.2.2.1, (hb i j hi hj).2.2.2.2.2⟩) hu0 hu1 hv0 hv1
  exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

/-- Exact closed-form evaluation of the pure-`ℚ` stereographic `(1, 1, 2)` 90° quadratic Bézier arc:
`(X, Y, W) = (r(1 - t²), 2rt, 1 + t²)`. -/
public theorem stereoArc90_eval_eq (r t : CReal) :
    sumUpTo (fun i => bernstein 2 i t * (stereoArc90Ctrl r i).w) 2 = 1 + t * t ∧
    sumUpTo (fun i => bernstein 2 i t * (stereoArc90Ctrl r i).w * (stereoArc90Ctrl r i).x) 2 =
      r * (1 - t * t) ∧
    sumUpTo (fun i => bernstein 2 i t * (stereoArc90Ctrl r i).w * (stereoArc90Ctrl r i).y) 2 =
      r * ((2 : CReal) * t) := by
  have hb0 : bernstein 2 0 t = ((1 : CReal) - t) * ((1 : CReal) - t) := by
    change CReal.ofRat ((1 : Int) : Rat) * 1 * ((1 - t) * ((1 - t) * 1)) = _
    rw [Rat.intCast_one]; grind
  have hb1 : bernstein 2 1 t = (2 : CReal) * t * ((1 : CReal) - t) := by
    change CReal.ofRat ((2 : Int) : Rat) * (t * 1) * ((1 - t) * 1) = _
    rw [Rat.intCast_ofNat]; grind
  have hb2 : bernstein 2 2 t = t * t := by
    change CReal.ofRat ((1 : Int) : Rat) * (t * (t * 1)) * 1 = _
    rw [Rat.intCast_one]; grind
  dsimp only [sumUpTo, stereoArc90Ctrl]
  rw [hb0, hb1, hb2]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- **Exact Pure-`ℚ` Stereographic 90° Circular Arc**: for `r > 0` and `t ∈ [0, 1]`, the
`(1, 1, 2)` rational Bézier arc has strictly positive denominator `W(t) = 1 + t² > 0` and lies
identically on the circle `x² + y² = r²` (zero `√2`!). -/
public theorem stereoArc90_on_circle (r : CReal) (_hr : (0 : CReal) < r)
    (t : CReal) (_ht0 : (0 : CReal) ≤ t) (_ht1 : t ≤ 1) :
    let W := sumUpTo (fun i => bernstein 2 i t * (stereoArc90Ctrl r i).w) 2
    let X :=
      sumUpTo (fun i => bernstein 2 i t * (stereoArc90Ctrl r i).w * (stereoArc90Ctrl r i).x) 2
    let Y :=
      sumUpTo (fun i => bernstein 2 i t * (stereoArc90Ctrl r i).w * (stereoArc90Ctrl r i).y) 2
    (0 : CReal) < W ∧ (X / W) * (X / W) + (Y / W) * (Y / W) = r * r := by
  obtain ⟨hW, hX, hY⟩ := stereoArc90_eval_eq r t
  dsimp only
  rw [hW, hX, hY]
  have ht2 : (0 : CReal) ≤ t * t := CReal.sq_nonneg t
  have hWpos : (0 : CReal) < 1 + t * t := by grind
  refine ⟨hWpos, ?_⟩
  have hWne : 1 + t * t ≠ 0 := hWpos.2.symm
  have hcan : (1 + t * t) * (1 + t * t)⁻¹ = 1 := CReal.mul_inv_cancel hWne
  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
  calc
    r * (1 - t * t) * (1 + t * t)⁻¹ * (r * (1 - t * t) * (1 + t * t)⁻¹) +
        r * ((2 : CReal) * t) * (1 + t * t)⁻¹ * (r * ((2 : CReal) * t) * (1 + t * t)⁻¹)
        = (r * r) * (((1 + t * t) * (1 + t * t)⁻¹) * ((1 + t * t) * (1 + t * t)⁻¹)) := by grind
    _ = r * r := by rw [hcan]; grind

/-! ## 5. Disjoint Regularized CSG Boolean Identities -/

public theorem represents_disjoint_union_setEq {S_A S_B : Set3}
    (hA : IsRegularClosed S_A) (hB : IsRegularClosed S_B) (_hDisj : SetDisjoint3 S_A S_B) :
    SetEq3 (RegUnion S_A S_B) (fun p => S_A p ∨ S_B p) := by
  intro p
  constructor
  · intro hp
    have hcl : Closure (fun q => S_A q ∨ S_B q) p :=
      at_closure_mono (fun q hq => at_interior_subset hq) hp
    exact isClosed3_union (isClosed3_of_isRegularClosed hA) (isClosed3_of_isRegularClosed hB) p hcl
  · intro hp
    rcases hp with hAp | hBp
    · exact at_closure_mono (fun q hq => at_interior_mono (fun z hz => Or.inl hz) hq)
        ((hA p).mp hAp)
    · exact at_closure_mono (fun q hq => at_interior_mono (fun z hz => Or.inr hz) hq)
        ((hB p).mp hBp)

public theorem represents_disjoint_inter_setEq {S_A S_B : Set3}
    (_hA : IsRegularClosed S_A) (_hB : IsRegularClosed S_B) (hDisj : SetDisjoint3 S_A S_B) :
    SetEq3 (RegInter S_A S_B) (fun _ => False) := by
  intro p
  constructor
  · intro hp
    obtain ⟨q, _, hInt⟩ := hp 1 CReal.zero_lt_one
    obtain ⟨hAq, hBq⟩ := at_interior_subset hInt
    exact hDisj q hAq hBq
  · intro h; exact False.elim h

public theorem represents_disjoint_diff_setEq {S_A S_B : Set3}
    (hA : IsRegularClosed S_A) (_hB : IsRegularClosed S_B) (hDisj : SetDisjoint3 S_A S_B) :
    SetEq3 (RegDiff S_A S_B) S_A := by
  have heq : SetEq3 (fun p => S_A p ∧ ¬ S_B p) S_A :=
    fun p => ⟨fun h => h.1, fun h => ⟨h, hDisj p h⟩⟩
  intro p
  exact (regularize_congr heq p).trans (hA p).symm

/-! ## 6. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 setEq3_refl
#assert_std3 setEq3_symm
#assert_std3 setEq3_trans
#assert_std3 interior_congr
#assert_std3 closure_congr
#assert_std3 regularize_congr
#assert_std3 dense_agreement_uniqueness
#assert_std3 isRegularClosed_of_eq
#assert_std3 isClosed3_closure
#assert_std3 isClosed3_of_isRegularClosed
#assert_std3 isClosed3_union
#assert_std3 box3_disjoint_of_overlaps_false
#assert_std3 box3_union_wf
#assert_std3 box3_union_left
#assert_std3 box3_union_right
#assert_std3 bernstein_nonneg
#assert_std3 bernstein_partition_of_unity
#assert_std3 bezier_convex_hull_sound
#assert_std3 stereoArc90_eval_eq
#assert_std3 stereoArc90_on_circle
#assert_std3 represents_disjoint_union_setEq
#assert_std3 represents_disjoint_inter_setEq
#assert_std3 represents_disjoint_diff_setEq

end LeanQbe.T.Examples.BRep.Proofs
