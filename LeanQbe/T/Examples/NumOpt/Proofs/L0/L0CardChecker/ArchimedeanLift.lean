/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.ArchimedeanLift`: Universal `ℚ^p → R^p` `L0C1` Rashomon Lift

Lifts rational `L0C1` Best-`M` Rashomon and `M = 1` global optimality certificates (with arbitrary
combination of `EXACT_K`, `COMP_DISTINCT`, and `MIN_EFFECT`) from `ℚ^p` to **every**
`[ArchimedeanField R]` (`ℝ^p`, constructive reals, or `ℚ^p`, `<= std3`).
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ArchimedeanLift

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs

@[expose] public section

/-- Convert a finite-box `L0C1ValidProb` `UnifiedProb` into an exact `L0BwenProb`. -/
def toL0C1BwenProb (P : UnifiedProb) (lam0 : RVec P.p) {flags : BitVec 64} {nComps : Nat}
    {compId : Fin P.p → Nat} (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j) :
    L0BwenProb P.n P.p where
  toBwenProblem := P.toBwenProblem loVal hiVal hlo hhi hcurv
  lam0 := lam0
  hlam0 := fun j => (hVal.2.2.2.1 j).2.2
  hzero := fun j => by
    have ⟨h1, h2, _⟩ := hVal.2.2.2.1 j
    rw [hlo j] at h1; rw [hhi j] at h2
    exact ⟨h1, h2⟩

/-- Real-valued (`[ArchimedeanField R]`) `COMP_DISTINCT` constraint (`compId`). -/
def CompDisjointFeasR {p : Nat} {R : Type u} [ArchimedeanField R]
    (compId : Fin p → Nat) (β : Fin p → R) : Prop :=
  ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → compId j₁ = compId j₂ → β j₁ = 0 ∨ β j₂ = 0

/-- Full real-valued (`[ArchimedeanField R]`) `L0C1` feasibility combining Box, Cardinality
(`‖β‖₀ ≤ K` or `= K`), optional `MIN_EFFECT` (`|β_j| ≥ δ_min`), and optional `COMP_DISTINCT`. -/
def L0C1FeasR {R : Type u} [ArchimedeanField R] {P : UnifiedProb} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps : Nat} {compId : Fin P.p → Nat}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (K : Nat) (dmin : Rat) (β : Fin P.p → R) : Prop :=
  (toL0C1BwenProb P lam0 hVal loVal hiVal hlo hhi hcurv).toBwenProblem.BoxFeasR β ∧
  CardFeasR (l0c1CardMode flags K) β ∧
  (l0c1HasMinEff flags = true → MinEffectFeasR dmin β) ∧
  (l0c1HasCompDist flags = true → CompDisjointFeasR compId β)

/-- Unbounded-box real-valued (`[ArchimedeanField R]`) `L0C1` feasibility directly on `UnifiedProb`
with arbitrary `Option Rat` bounds (finite boxes, nonnegative half-lines `[0, +∞)^p`, unconstrained
`(-∞, +∞)^p`, and zero-curvature columns — ZERO `hlo`/`hhi`/`hcurv`). -/
def L0C1UnboundedFeasR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (flags : BitVec 64) (K : Nat) (dmin : Rat)
    (compId : Fin P.p → Nat) (β : Fin P.p → R) : Prop :=
  P.BoxFeasR β ∧
  CardFeasR (l0c1CardMode flags K) β ∧
  (l0c1HasMinEff flags = true → MinEffectFeasR dmin β) ∧
  (l0c1HasCompDist flags = true → CompDisjointFeasR compId β)

end

private theorem unifiedL0Obj_eq_primalL0Obj {P : UnifiedProb} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps : Nat} {compId : Fin P.p → Nat}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j) (β : RVec P.p) :
    unifiedL0Obj P lam0 β =
      (toL0C1BwenProb P lam0 hVal loVal hiVal hlo hhi hcurv).primalL0Obj β := by
  unfold unifiedL0Obj L0BwenProb.primalL0Obj L0BwenProb.primalL0Coord BwenProblem.res
    BwenProblem.matVec BwenProblem.penCoord toL0C1BwenProb UnifiedProb.toBwenProblem
    UnifiedProb.res UnifiedProb.matVec UnifiedProb.penCoord
  rfl

private theorem boxFeas_iff_l0c1 {P : UnifiedProb} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps : Nat} {compId : Fin P.p → Nat}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j) (β : RVec P.p) :
    (toL0C1BwenProb P lam0 hVal loVal hiVal hlo hhi hcurv).BoxFeas β ↔ P.BoxFeas β := by
  constructor
  · intro h j; have ⟨h1, h2⟩ := h j
    unfold loSat hiSat; rw [hlo j, hhi j]; exact ⟨h1, h2⟩
  · intro h j; have ⟨h1, h2⟩ := h j
    unfold loSat at h1; unfold hiSat at h2; rw [hlo j] at h1; rw [hhi j] at h2; exact ⟨h1, h2⟩

private theorem cardFeas_of_eq' {p : Nat} {R : Type u} [ArchimedeanField R]
    {mode : CardMode} {q : RVec p} {β' : Fin p → R}
    (hcard : CardFeasR mode β') (heq : supportCount q = supportSizeR β') :
    CardFeas mode q := by
  cases mode with
  | atMost K => dsimp only [CardFeas, CardFeasR] at hcard ⊢; omega
  | exact K => dsimp only [CardFeas, CardFeasR] at hcard ⊢; omega

private theorem compDisjoint_of_supp {p : Nat} {R : Type u} [ArchimedeanField R]
    {compId : Fin p → Nat} {q : RVec p} {β' : Fin p → R}
    (hcd : CompDisjointFeasR compId β') (hsupp : ∀ j : Fin p, q j = 0 ↔ β' j = 0) :
    CompDisjointFeasNat compId q := fun j₁ j₂ hne hcid => by
  rcases hcd j₁ j₂ hne hcid with h1 | h2
  · exact Or.inl ((hsupp j₁).mpr h1)
  · exact Or.inr ((hsupp j₂).mpr h2)

private theorem absR_ofRat_eq {R : Type u} [ArchimedeanField R] (x : Rat) :
    absR (ofRat (R := R) x) = ofRat x.abs := by
  rw [rat_abs_eq]; by_cases h0 : 0 ≤ x
  · simp only [h0, ↓reduceIte]; exact absR_of_nonneg (ofRat_nonneg h0)
  · simp only [h0, ↓reduceIte]
    have hnn : 0 ≤ -x := by grind
    rw [← absR_neg, ← ofRat_neg, absR_of_nonneg (ofRat_nonneg hnn)]

private theorem arch_lt_of_le_of_lt {R : Type u} [ArchimedeanField R] {a b c : R}
    (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at h2 ⊢
  exact ⟨le_trans h1 h2.1, fun hca => h2.2 (le_trans hca h1)⟩

private theorem arch_add_lt_add_right {R : Type u} [ArchimedeanField R] {a b c : R}
    (h : a < b) : a + c < b + c := by
  rw [lt_iff_le_not_le] at h ⊢
  exact ⟨add_le_add_right h.1 c, fun hle => h.2 (le_of_add_le_add_right hle)⟩

private theorem arch_sub_lt_of_near {R : Type u} [ArchimedeanField R] {a b c ε : R}
    (hab : a ≤ b) (hbc : absR (b - c) < ε) : a < c + ε := by
  have hlt : b - c < ε := arch_lt_of_le_of_lt (le_absR (b - c)) hbc
  have h1 : (b - c) + c < ε + c := arch_add_lt_add_right hlt
  have ha1 : (b - c) + c = b := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  rw [ha1, add_comm ε c] at h1
  exact arch_lt_of_le_of_lt hab h1

private theorem arch_gap_of_sub_le {R : Type u} [ArchimedeanField R] {p b t : R}
    (h : p - t ≤ b) : p - b ≤ t := by
  have h1 := add_le_add_right h t
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  have h2 := add_le_add_right h1 (-b)
  rw [← sub_eq_add_neg, add_comm b, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

private theorem l0c1Feas_to_R {R : Type u} [ArchimedeanField R] {P : UnifiedProb} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    {β : RVec P.p} (hβ : L0C1Feas P flags K dmin compId β) :
    L0C1FeasR (R := R) hVal loVal hiVal hlo hhi hcurv K dmin (fun j => ofRat (β j)) := by
  let L := toL0C1BwenProb P lam0 hVal loVal hiVal hlo hhi hcurv
  refine ⟨(L.toBwenProblem.boxFeasR_ofRat_iff β).mpr ((boxFeas_iff_l0c1 hVal loVal hiVal hlo hhi
    hcurv β).mpr hβ.1), ?_, ?_, ?_⟩
  · have hsz := L0BwenProb.supportSizeR_ofRat (R := R) β
    cases hm : l0c1CardMode flags K with
    | atMost k =>
      have hc := hβ.2.1; rw [hm] at hc; dsimp only [CardFeas] at hc
      dsimp only [CardFeasR]; rw [hsz]; exact hc
    | exact k =>
      have hc := hβ.2.1; rw [hm] at hc; dsimp only [CardFeas] at hc
      dsimp only [CardFeasR]; rw [hsz]; exact hc
  · intro hme j
    rcases hβ.2.2.1 hme j with hz | hge
    · exact Or.inl (by dsimp only; rw [hz]; exact ofRat_zero)
    · refine Or.inr ?_; dsimp only; rw [absR_ofRat_eq]; exact ofRat_le hge
  · intro hcd j₁ j₂ hne hcid
    rcases hβ.2.2.2 hcd j₁ j₂ hne hcid with h1 | h2
    · exact Or.inl (by dsimp only; rw [h1]; exact ofRat_zero)
    · exact Or.inr (by dsimp only; rw [h2]; exact ofRat_zero)

private theorem l0c1_exists_rat_approx {R : Type u} [ArchimedeanField R]
    {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64} {nComps K : Nat} {dmin : Rat}
    {compId : Fin P.p → Nat}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hdmin : l0c1HasMinEff flags = true → 0 ≤ dmin)
    {β' : Fin P.p → R}
    (hβ' : L0C1FeasR hVal loVal hiVal hlo hhi hcurv K dmin β')
    {ε : R} (hε : 0 < ε) :
    let L := toL0C1BwenProb P lam0 hVal loVal hiVal hlo hhi hcurv
    ∃ q : RVec P.p,
      L0C1Feas P flags K dmin compId q ∧
      (∀ j : Fin P.p, q j = 0 ↔ β' j = 0) ∧
      absR (L.objR (fun j => ofRat (q j)) - L.objR β') < ε := by
  intro L
  let δ : Rat := if l0c1HasMinEff flags then dmin else 0
  have hδ0 : 0 ≤ δ := by
    dsimp only [δ]; by_cases h : l0c1HasMinEff flags = true
    · simp only [h, ↓reduceIte]; exact hdmin h
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
  have hmeR : MinEffectFeasR δ β' := by
    dsimp only [δ]; by_cases h : l0c1HasMinEff flags = true
    · simp only [h, ↓reduceIte]; exact hβ'.2.2.1 h
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      intro j; exact Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β' j))
  obtain ⟨q, hqB, hqS, hqC, hqM, hqNear⟩ :=
    L.exists_rat_approx_same_supp hδ0 β' hβ'.1 hmeR hε
  refine ⟨q, ⟨(boxFeas_iff_l0c1 hVal loVal hiVal hlo hhi hcurv q).mp hqB,
    cardFeas_of_eq' hβ'.2.1 hqC, fun hme => ?_,
    fun hcd => compDisjoint_of_supp (hβ'.2.2.2 hcd) hqS⟩,
    hqS, hqNear⟩
  dsimp only [δ] at hqM; rwa [ite_eq_left hme] at hqM

private theorem l0c1UnboundedFeas_to_R {R : Type u} [ArchimedeanField R]
    {P : UnifiedProb} {flags : BitVec 64} {K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {β : RVec P.p} (hβ : L0C1Feas P flags K dmin compId β) :
    L0C1UnboundedFeasR (R := R) P flags K dmin compId (fun j => ofRat (β j)) := by
  refine ⟨(P.boxFeasR_ofRat_iff β).mpr hβ.1,
    (L0BwenProb.cardFeasR_ofRat_iff (l0c1CardMode flags K) β).mpr hβ.2.1,
    fun hme => (L0BwenProb.minEffectFeasR_ofRat_iff dmin β).mpr (hβ.2.2.1 hme),
    fun hcd j₁ j₂ hne hcid => ?_⟩
  rcases hβ.2.2.2 hcd j₁ j₂ hne hcid with h1 | h2
  · exact Or.inl (by dsimp only; rw [h1]; exact ofRat_zero)
  · exact Or.inr (by dsimp only; rw [h2]; exact ofRat_zero)

private theorem l0c1_unbounded_exists_rat_approx {R : Type u} [ArchimedeanField R]
    {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64} {nComps K : Nat} {dmin : Rat}
    {compId : Fin P.p → Nat}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (hdmin : l0c1HasMinEff flags = true → 0 ≤ dmin)
    {β' : Fin P.p → R}
    (hβ' : L0C1UnboundedFeasR P flags K dmin compId β')
    {ε : R} (hε : 0 < ε) :
    ∃ q : RVec P.p,
      L0C1Feas P flags K dmin compId q ∧
      (∀ j : Fin P.p, q j = 0 ↔ β' j = 0) ∧
      absR (P.l0ObjR lam0 (fun j => ofRat (q j)) - P.l0ObjR lam0 β') < ε := by
  let δ : Rat := if l0c1HasMinEff flags then dmin else 0
  have hδ0 : 0 ≤ δ := by
    dsimp only [δ]; by_cases h : l0c1HasMinEff flags = true
    · simp only [h, ↓reduceIte]; exact hdmin h
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
  have hmeR : MinEffectFeasR δ β' := by
    dsimp only [δ]; by_cases h : l0c1HasMinEff flags = true
    · simp only [h, ↓reduceIte]; exact hβ'.2.2.1 h
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      intro j; exact Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β' j))
  obtain ⟨q, hqB, hqS, hqC, hqM, hqNear⟩ :=
    P.exists_rat_approx_l0_same_supp lam0 hVal.2.1 hδ0 β' hβ'.1 hmeR hε
  refine ⟨q, ⟨hqB, cardFeas_of_eq' hβ'.2.1 hqC, fun hme => ?_,
    fun hcd => compDisjoint_of_supp (hβ'.2.2.2 hcd) hqS⟩,
    hqS, hqNear⟩
  dsimp only [δ] at hqM; rwa [ite_eq_left hme] at hqM

public section

/-- **Universal `ℚ^p → R^p` Lift for `L0C1` Best-`M` Rashomon Certificates (`<= std3`):**
Lifts any rational `L0C1` Rashomon pool optimality certificate (supporting arbitrary combinations of
`EXACT_K`, `COMP_DISTINCT`, and `MIN_EFFECT`) to EVERY `[ArchimedeanField R]` (`ℝ^p`). -/
theorem l0c1_rashomon_lift_to_archimedean {R : Type u} [ArchimedeanField R]
    {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64} {nComps K M : Nat} {dmin tol : Rat}
    {compId : Fin P.p → Nat} {pool : TopMPool P.p}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hdmin : l0c1HasMinEff flags = true → 0 ≤ dmin)
    (hPV : L0C1PoolValid P lam0 flags K dmin compId M pool)
    (hDom : ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β →
      (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧
        pool.pHi (M - 1) - unifiedL0Obj P lam0 β ≤ tol ∧
        unifiedL0Obj P lam0 (pool.beta (M - 1)) - unifiedL0Obj P lam0 β ≤ tol)
    (hPerS : ∀ a : Nat, a < pool.len →
      ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β → suppEq β (pool.beta a) →
        pool.pHi a - unifiedL0Obj P lam0 β ≤ tol ∧
        unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ tol) :
    let L := toL0C1BwenProb P lam0 hVal loVal hiVal hlo hhi hcurv
    (∀ a : Nat, a < pool.len →
      L0C1FeasR (R := R) hVal loVal hiVal hlo hhi hcurv K dmin (fun j => ofRat (pool.beta a j)) ∧
      L.objR (fun j => ofRat (pool.beta a j)) ≤ ofRat (R := R) (pool.pHi a)) ∧
    (∀ β' : Fin P.p → R, L0C1FeasR hVal loVal hiVal hlo hhi hcurv K dmin β' →
      (∀ a : Nat, a < pool.len → ¬ suppEqR β' (fun j => ofRat (pool.beta a j))) →
      pool.len = M ∧ 0 < M ∧
        ofRat (R := R) (pool.pHi (M - 1)) - L.objR β' ≤ ofRat tol ∧
        L.objR (fun j => ofRat (pool.beta (M - 1) j)) - L.objR β' ≤ ofRat tol) ∧
    (∀ a : Nat, a < pool.len →
      ∀ β' : Fin P.p → R, L0C1FeasR hVal loVal hiVal hlo hhi hcurv K dmin β' →
        suppEqR β' (fun j => ofRat (pool.beta a j)) →
        ofRat (R := R) (pool.pHi a) - L.objR β' ≤ ofRat tol ∧
        L.objR (fun j => ofRat (pool.beta a j)) - L.objR β' ≤ ofRat tol) := by
  intro L
  have hEntry : ∀ a : Nat, a < pool.len →
      L0C1FeasR (R := R) hVal loVal hiVal hlo hhi hcurv K dmin (fun j => ofRat (pool.beta a j)) ∧
      L.objR (R := R) (fun j => ofRat (pool.beta a j)) ≤ ofRat (R := R) (pool.pHi a) :=
    fun a ha => by
    have ⟨hf, hle⟩ := hPV.2.1 a ha
    refine ⟨l0c1Feas_to_R hVal loVal hiVal hlo hhi hcurv hf, ?_⟩
    rw [L.objR_ofRat, ← unifiedL0Obj_eq_primalL0Obj hVal loVal hiVal hlo hhi hcurv]
    exact ofRat_le hle
  refine ⟨hEntry, ?_, ?_⟩
  · intro β' hβ' hnot
    obtain ⟨q0, hq0F, hq0S, _⟩ :=
      l0c1_exists_rat_approx hVal loVal hiVal hlo hhi hcurv hdmin hβ' (zero_lt_one (R := R))
    have hq0Not : ∀ a < pool.len, ¬ suppEq q0 (pool.beta a) := fun a ha hsq =>
      hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hq0S j).symm.trans (hsq j)
    have ⟨hfull, hMpos, _, _⟩ := hDom q0 hq0F hq0Not
    have hbound : ofRat (R := R) (pool.pHi (M - 1) - tol) ≤ L.objR β' := by
      apply le_of_forall_pos_lt; intro ε hε
      obtain ⟨q, hqF, hqS, hnear⟩ :=
        l0c1_exists_rat_approx hVal loVal hiVal hlo hhi hcurv hdmin hβ' hε
      have hqNot : ∀ a < pool.len, ¬ suppEq q (pool.beta a) := fun a ha hsq =>
        hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hqS j).symm.trans (hsq j)
      have hqOpt := (hDom q hqF hqNot).2.2.1
      have hbd : ofRat (R := R) (pool.pHi (M - 1) - tol) ≤ L.objR (fun j => ofRat (q j)) := by
        rw [L.objR_ofRat, ← unifiedL0Obj_eq_primalL0Obj hVal loVal hiVal hlo hhi hcurv]
        exact ofRat_le (by grind)
      exact arch_sub_lt_of_near hbd hnear
    rw [ofRat_sub] at hbound
    have hobjM := (hEntry (M - 1) (by omega)).2
    have hgap1 : ofRat (R := R) (pool.pHi (M - 1)) - L.objR β' ≤ ofRat tol :=
      arch_gap_of_sub_le hbound
    have hgap2 : L.objR (fun j => ofRat (pool.beta (M - 1) j)) - L.objR β' ≤ ofRat tol :=
      le_trans (by rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_right hobjM _) hgap1
    exact ⟨hfull, hMpos, hgap1, hgap2⟩
  · intro a ha β' hβ' hsupp
    have hbound : ofRat (R := R) (pool.pHi a - tol) ≤ L.objR β' := by
      apply le_of_forall_pos_lt; intro ε hε
      obtain ⟨q, hqF, hqS, hnear⟩ :=
        l0c1_exists_rat_approx hVal loVal hiVal hlo hhi hcurv hdmin hβ' hε
      have hqSupp : suppEq q (pool.beta a) := fun j => by
        have hs := hsupp j; rw [ofRat_eq_zero_iff] at hs; exact (hqS j).trans hs
      have hqOpt := (hPerS a ha q hqF hqSupp).1
      have hbd : ofRat (R := R) (pool.pHi a - tol) ≤ L.objR (fun j => ofRat (q j)) := by
        rw [L.objR_ofRat, ← unifiedL0Obj_eq_primalL0Obj hVal loVal hiVal hlo hhi hcurv]
        exact ofRat_le (by grind)
      exact arch_sub_lt_of_near hbd hnear
    rw [ofRat_sub] at hbound
    have hobjA := (hEntry a ha).2
    have hgap1 : ofRat (R := R) (pool.pHi a) - L.objR β' ≤ ofRat tol :=
      arch_gap_of_sub_le hbound
    have hgap2 : L.objR (fun j => ofRat (pool.beta a j)) - L.objR β' ≤ ofRat tol :=
      le_trans (by rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_right hobjA _) hgap1
    exact ⟨hgap1, hgap2⟩

/-- **Universal `ℚ^p → R^p` Lift for `L0C1` `M = 1` Global Optimality (`<= std3`):** -/
theorem l0c1_global_opt_lift_to_archimedean {R : Type u} [ArchimedeanField R]
    {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64} {nComps K : Nat} {dmin tol : Rat}
    {compId : Fin P.p → Nat} {βOut : RVec P.p} {pHi : Rat}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hdmin : l0c1HasMinEff flags = true → 0 ≤ dmin)
    (hOutF : L0C1Feas P flags K dmin compId βOut)
    (hOutP : unifiedL0Obj P lam0 βOut ≤ pHi)
    (hOpt : ∀ γ : RVec P.p, L0C1Feas P flags K dmin compId γ →
      pHi - unifiedL0Obj P lam0 γ ≤ tol ∧ unifiedL0Obj P lam0 βOut - unifiedL0Obj P lam0 γ ≤ tol) :
    let L := toL0C1BwenProb P lam0 hVal loVal hiVal hlo hhi hcurv
    L0C1FeasR (R := R) hVal loVal hiVal hlo hhi hcurv K dmin (fun j => ofRat (βOut j)) ∧
    L.objR (fun j => ofRat (βOut j)) ≤ ofRat (R := R) pHi ∧
    ∀ β' : Fin P.p → R, L0C1FeasR hVal loVal hiVal hlo hhi hcurv K dmin β' →
      ofRat (R := R) pHi - L.objR β' ≤ ofRat tol ∧
      L.objR (fun j => ofRat (βOut j)) - L.objR β' ≤ ofRat tol := by
  intro L
  have hFeasR := l0c1Feas_to_R (R := R) hVal loVal hiVal hlo hhi hcurv hOutF
  have hObjR : L.objR (R := R) (fun j => ofRat (βOut j)) ≤ ofRat (R := R) pHi := by
    rw [L.objR_ofRat, ← unifiedL0Obj_eq_primalL0Obj hVal loVal hiVal hlo hhi hcurv]
    exact ofRat_le hOutP
  refine ⟨hFeasR, hObjR, fun β' hβ' => ?_⟩
  have hbound : ofRat (R := R) (pHi - tol) ≤ L.objR β' := by
    apply le_of_forall_pos_lt; intro ε hε
    obtain ⟨q, hqF, _, hnear⟩ :=
      l0c1_exists_rat_approx hVal loVal hiVal hlo hhi hcurv hdmin hβ' hε
    have hqOpt := (hOpt q hqF).1
    have hbd : ofRat (R := R) (pHi - tol) ≤ L.objR (fun j => ofRat (q j)) := by
      rw [L.objR_ofRat, ← unifiedL0Obj_eq_primalL0Obj hVal loVal hiVal hlo hhi hcurv]
      exact ofRat_le (by grind)
    exact arch_sub_lt_of_near hbd hnear
  rw [ofRat_sub] at hbound
  have hgap1 : ofRat (R := R) pHi - L.objR β' ≤ ofRat tol := arch_gap_of_sub_le hbound
  exact ⟨hgap1, le_trans (by rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_right hObjR _)
    hgap1⟩

/-- **Unbounded-Box Universal `ℚ^p → R^p` Lift for `L0C1` Best-`M` Rashomon (`<= std3`):**
Works on arbitrary `Option Rat` bounds (incl. `[0, +∞)^p` and `(-∞, +∞)^p`) and zero-curvature
columns (ZERO `hlo`/`hhi`/`hcurv`) via `UnifiedProb.exists_rat_approx_l0_same_supp`. -/
theorem l0c1_rashomon_unbounded_lift_to_archimedean {R : Type u} [ArchimedeanField R]
    {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64} {nComps K M : Nat} {dmin tol : Rat}
    {compId : Fin P.p → Nat} {pool : TopMPool P.p}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (hdmin : l0c1HasMinEff flags = true → 0 ≤ dmin)
    (hPV : L0C1PoolValid P lam0 flags K dmin compId M pool)
    (hDom : ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β →
      (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧
        pool.pHi (M - 1) - unifiedL0Obj P lam0 β ≤ tol ∧
        unifiedL0Obj P lam0 (pool.beta (M - 1)) - unifiedL0Obj P lam0 β ≤ tol)
    (hPerS : ∀ a : Nat, a < pool.len →
      ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β → suppEq β (pool.beta a) →
        pool.pHi a - unifiedL0Obj P lam0 β ≤ tol ∧
        unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ tol) :
    (∀ a : Nat, a < pool.len →
      L0C1UnboundedFeasR (R := R) P flags K dmin compId (fun j => ofRat (pool.beta a j)) ∧
      P.l0ObjR lam0 (fun j => ofRat (R := R) (pool.beta a j)) ≤ ofRat (R := R) (pool.pHi a)) ∧
    (∀ β' : Fin P.p → R, L0C1UnboundedFeasR P flags K dmin compId β' →
      (∀ a : Nat, a < pool.len → ¬ suppEqR β' (fun j => ofRat (pool.beta a j))) →
      pool.len = M ∧ 0 < M ∧
        ofRat (R := R) (pool.pHi (M - 1)) - P.l0ObjR lam0 β' ≤ ofRat tol ∧
        P.l0ObjR lam0 (fun j => ofRat (pool.beta (M - 1) j)) - P.l0ObjR lam0 β' ≤ ofRat tol) ∧
    (∀ a : Nat, a < pool.len →
      ∀ β' : Fin P.p → R, L0C1UnboundedFeasR P flags K dmin compId β' →
        suppEqR β' (fun j => ofRat (pool.beta a j)) →
        ofRat (R := R) (pool.pHi a) - P.l0ObjR lam0 β' ≤ ofRat tol ∧
        P.l0ObjR lam0 (fun j => ofRat (pool.beta a j)) - P.l0ObjR lam0 β' ≤ ofRat tol) := by
  have hEntry : ∀ a : Nat, a < pool.len →
      L0C1UnboundedFeasR (R := R) P flags K dmin compId (fun j => ofRat (pool.beta a j)) ∧
      P.l0ObjR lam0 (fun j => ofRat (R := R) (pool.beta a j)) ≤ ofRat (R := R) (pool.pHi a) :=
    fun a ha => by
    have ⟨hf, hle⟩ := hPV.2.1 a ha
    refine ⟨l0c1UnboundedFeas_to_R hf, ?_⟩
    rw [P.l0ObjR_ofRat]; exact ofRat_le hle
  refine ⟨hEntry, ?_, ?_⟩
  · intro β' hβ' hnot
    obtain ⟨q0, hq0F, hq0S, _⟩ :=
      l0c1_unbounded_exists_rat_approx hVal hdmin hβ' (zero_lt_one (R := R))
    have hq0Not : ∀ a < pool.len, ¬ suppEq q0 (pool.beta a) := fun a ha hsq =>
      hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hq0S j).symm.trans (hsq j)
    have ⟨hfull, hMpos, _, _⟩ := hDom q0 hq0F hq0Not
    have hbound : ofRat (R := R) (pool.pHi (M - 1) - tol) ≤ P.l0ObjR lam0 β' := by
      apply le_of_forall_pos_lt; intro ε hε
      obtain ⟨q, hqF, hqS, hnear⟩ :=
        l0c1_unbounded_exists_rat_approx hVal hdmin hβ' hε
      have hqNot : ∀ a < pool.len, ¬ suppEq q (pool.beta a) := fun a ha hsq =>
        hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hqS j).symm.trans (hsq j)
      have hqOpt := (hDom q hqF hqNot).2.2.1
      have hbd : ofRat (R := R) (pool.pHi (M - 1) - tol) ≤
          P.l0ObjR lam0 (fun j => ofRat (q j)) := by
        rw [P.l0ObjR_ofRat]; exact ofRat_le (by change _ ≤ unifiedL0Obj P lam0 q; grind)
      exact arch_sub_lt_of_near hbd hnear
    rw [ofRat_sub] at hbound
    have hobjM := (hEntry (M - 1) (by omega)).2
    have hgap1 : ofRat (R := R) (pool.pHi (M - 1)) - P.l0ObjR lam0 β' ≤ ofRat tol :=
      arch_gap_of_sub_le hbound
    have hgap2 :
        P.l0ObjR lam0 (fun j => ofRat (pool.beta (M - 1) j)) - P.l0ObjR lam0 β' ≤ ofRat tol :=
      le_trans (by rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_right hobjM _) hgap1
    exact ⟨hfull, hMpos, hgap1, hgap2⟩
  · intro a ha β' hβ' hsupp
    have hbound : ofRat (R := R) (pool.pHi a - tol) ≤ P.l0ObjR lam0 β' := by
      apply le_of_forall_pos_lt; intro ε hε
      obtain ⟨q, hqF, hqS, hnear⟩ :=
        l0c1_unbounded_exists_rat_approx hVal hdmin hβ' hε
      have hqSupp : suppEq q (pool.beta a) := fun j => by
        have hs := hsupp j; rw [ofRat_eq_zero_iff] at hs; exact (hqS j).trans hs
      have hqOpt := (hPerS a ha q hqF hqSupp).1
      have hbd : ofRat (R := R) (pool.pHi a - tol) ≤ P.l0ObjR lam0 (fun j => ofRat (q j)) := by
        rw [P.l0ObjR_ofRat]; exact ofRat_le (by change _ ≤ unifiedL0Obj P lam0 q; grind)
      exact arch_sub_lt_of_near hbd hnear
    rw [ofRat_sub] at hbound
    have hobjA := (hEntry a ha).2
    have hgap1 : ofRat (R := R) (pool.pHi a) - P.l0ObjR lam0 β' ≤ ofRat tol :=
      arch_gap_of_sub_le hbound
    have hgap2 : P.l0ObjR lam0 (fun j => ofRat (pool.beta a j)) - P.l0ObjR lam0 β' ≤ ofRat tol :=
      le_trans (by rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_right hobjA _) hgap1
    exact ⟨hgap1, hgap2⟩

/-- **Unbounded-Box Universal `ℚ^p → R^p` Lift for `L0C1` `M = 1` Global Optimality (`<= std3`):**
Works on arbitrary `Option Rat` bounds (ZERO `hlo`/`hhi`/`hcurv`). -/
theorem l0c1_global_opt_unbounded_lift_to_archimedean {R : Type u} [ArchimedeanField R]
    {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64} {nComps K : Nat} {dmin tol : Rat}
    {compId : Fin P.p → Nat} {βOut : RVec P.p} {pHi : Rat}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (hdmin : l0c1HasMinEff flags = true → 0 ≤ dmin)
    (hOutF : L0C1Feas P flags K dmin compId βOut)
    (hOutP : unifiedL0Obj P lam0 βOut ≤ pHi)
    (hOpt : ∀ γ : RVec P.p, L0C1Feas P flags K dmin compId γ →
      pHi - unifiedL0Obj P lam0 γ ≤ tol ∧ unifiedL0Obj P lam0 βOut - unifiedL0Obj P lam0 γ ≤ tol) :
    L0C1UnboundedFeasR (R := R) P flags K dmin compId (fun j => ofRat (βOut j)) ∧
    P.l0ObjR lam0 (fun j => ofRat (R := R) (βOut j)) ≤ ofRat (R := R) pHi ∧
    ∀ β' : Fin P.p → R, L0C1UnboundedFeasR P flags K dmin compId β' →
      ofRat (R := R) pHi - P.l0ObjR lam0 β' ≤ ofRat tol ∧
      P.l0ObjR lam0 (fun j => ofRat (βOut j)) - P.l0ObjR lam0 β' ≤ ofRat tol := by
  have hFeasR := l0c1UnboundedFeas_to_R (R := R) hOutF
  have hObjR : P.l0ObjR lam0 (fun j => ofRat (R := R) (βOut j)) ≤ ofRat (R := R) pHi := by
    rw [P.l0ObjR_ofRat]; exact ofRat_le hOutP
  refine ⟨hFeasR, hObjR, fun β' hβ' => ?_⟩
  have hbound : ofRat (R := R) (pHi - tol) ≤ P.l0ObjR lam0 β' := by
    apply le_of_forall_pos_lt; intro ε hε
    obtain ⟨q, hqF, _, hnear⟩ :=
      l0c1_unbounded_exists_rat_approx hVal hdmin hβ' hε
    have hqOpt := (hOpt q hqF).1
    have hbd : ofRat (R := R) (pHi - tol) ≤ P.l0ObjR lam0 (fun j => ofRat (q j)) := by
      rw [P.l0ObjR_ofRat]; exact ofRat_le (by change _ ≤ unifiedL0Obj P lam0 q; grind)
    exact arch_sub_lt_of_near hbd hnear
  rw [ofRat_sub] at hbound
  have hgap1 : ofRat (R := R) pHi - P.l0ObjR lam0 β' ≤ ofRat tol := arch_gap_of_sub_le hbound
  exact ⟨hgap1, le_trans (by rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_right hObjR _)
    hgap1⟩

end

#assert_std3 l0c1_rashomon_lift_to_archimedean
#assert_std3 l0c1_global_opt_lift_to_archimedean
#assert_std3 l0c1_rashomon_unbounded_lift_to_archimedean
#assert_std3 l0c1_global_opt_unbounded_lift_to_archimedean

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ArchimedeanLift
