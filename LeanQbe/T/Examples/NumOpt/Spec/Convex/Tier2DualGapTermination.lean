/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.Tier2BlockConvergence
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.DualGapTermination
import Init.Grind

/-!
# `NumOpt.Spec.Convex.Tier2DualGapTermination`: Pure Tier-0 Tier-2 Dual-Gap Termination (`<= std3`)

Closes the Tier-1 / Tier-2 asymmetry for `ELITIST_L12` and `GROUP_SGL` (and heterogeneous block
mixes with `ρMin > 0` under arbitrary finite, half-infinite, or unconstrained box bounds):
1. **Exact Arbitrary-Box Coordinate Conjugate (`UnifiedProb.optConjCoord`)** for `ρ_j > 0` with
   the exact 3-line strong-concavity gap identity:
   `P.penCoord j z* + P.optConjCoord j w - w * z* ≤ (w - w*)² / (2 * P.rho j)`.
2. **Exact Tier-2 Infimal-Convolution Strong Duality (`tier2_strong_duality`)**:
   Constructs the exact KKT block split `u*` and conjugate `h1*` for `BWEN`, `ELITIST`, and
   `GROUP_SGL` blocks such that every coordinate `β* j` maximizes `(v* j - u* j) z - penCoord j z`
   and strong duality holds with ZERO gap at `(β*, θ* = res β*)`.
3. **Exact First-Order Cancellation (`tier2_dual_gap_le_of_primal_err`)**:
   Proves that under `Tier2BlockRegime P` and strict block complementarity `Tier2StrictComp`,
   every first-order `O(√ε)` term cancels identically across Fit, `BWEN`, `ELITIST`, and
   `GROUP_SGL` blocks, giving a pure **linear-in-`ε`** infimal-convolution dual gap bound
   `P.unifiedObj β s - D_infconv(θ, u, h1) ≤ C_t2 * ε + E_t2_fp`!
4. **Computable `tier2DualGapFloor` & `tier2DualGapIterBound`**:
   Guarantees that once `max_iters ≥ tier2DualGapIterBound`, `bwen_verified_solve_arena`
   certifies `gap_hi ≤ tol` and halts with `obs.rc = 1#64`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

@[expose] public section

/-! ## 1. Arbitrary-Box Coordinate Conjugate (`ρ_j > 0`) & Strong-Concavity Identity -/

/-- Exact 1D Fenchel conjugate `sup_{z ∈ [lo j, hi j]} (v * z - penCoord j z)` when `0 < P.rho j`
(supports finite, half-infinite, and unconstrained `Option Rat` box bounds!). -/
def UnifiedProb.optConjCoord (P : UnifiedProb) (j : Fin P.p) (v : Rat) : Rat :=
  let z := optClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) v / P.rho j)
  v * z - P.penCoord j z

/-- Block infimal-convolution conjugate split `h1` term (`u_max² / (2 gw)` for Elitist, `0`
otherwise). -/
def tier2BlockH1 (P : UnifiedProb) (g : Fin P.effNg) (uMax : Rat) : Rat :=
  match P.gKind g with
  | .elitist => if 0 < P.gWeight g then ratSq uMax / (2 * P.gWeight g) else 0
  | _ => 0

/-- Strict block complementarity (`δ_sc > 0`) at a `UnifiedProb` global minimizer `(β*, s*)`:
- `ELITIST` (`gw > 0`): active coords satisfy `|β* j| ≥ δ_sc`; zero coords sit strictly inside the
  subdifferential `-(ln_j + cap*) + δ_sc ≤ v* j ≤ lp_j + cap* - δ_sc`.
- `GROUP_SGL` (`gw > 0`): active blocks satisfy `s* g = ‖β*_g‖₂ ≥ δ_sc`; zero blocks sit strictly
  inside the dual ball `‖soft(v*_g)‖₂ ≤ gw - δ_sc` (and `0 ∈ [lo, hi]` on the block). -/
def Tier2StrictComp (P : UnifiedProb) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat)
    (δ_sc : Rat) : Prop :=
  0 < δ_sc ∧
  P.BoxFeas βstar ∧ P.NormBounds βstar sStar ∧
  (∀ (γ : RVec P.p) (sγ : Fin P.effNg → Rat),
    P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) ∧
  (∀ g : Fin P.effNg,
    let vstar := P.xtVec (P.res βstar)
    (P.gKind g = .elitist → 0 < P.gWeight g →
      let capStar := P.gWeight g * rangeSum (P.g0 g) (P.g1 g) (fun j => (βstar j).abs)
      ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
        δ_sc ≤ (βstar j).abs ∨
        (βstar j = 0 ∧ -(P.lamNeg j + capStar) + δ_sc ≤ vstar j ∧
          vstar j ≤ P.lamPos j + capStar - δ_sc)) ∧
    (P.gKind g = .groupSgl → 0 < P.gWeight g →
      rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j)) = ratSq (sStar g) ∧
      (δ_sc ≤ sStar g ∨
        (sStar g = 0 ∧ δ_sc ≤ P.gWeight g ∧
          rangeSum (P.g0 g) (P.g1 g)
            (fun j => ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (vstar j))) ≤
            ratSq (P.gWeight g - δ_sc)))))

/-- Inactive-zero identification predicate for a primal iterate `β` relative to `(β*, s*)`. -/
def Tier2InactiveIdentified (P : UnifiedProb) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat)
    (β : RVec P.p) : Prop :=
  ∀ g : Fin P.effNg,
    (P.gKind g = .elitist → 0 < P.gWeight g →
      ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → βstar j = 0 → β j = 0) ∧
    (P.gKind g = .groupSgl → 0 < P.gWeight g → sStar g = 0 →
      ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → β j = 0)

/-- Exact KKT block split `u*` for `(P, β*, s*)` at `v* = Xᵀ res(β*)`. -/
def tier2KktSplit (P : UnifiedProb) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat)
    (g : Fin P.effNg) (j : Fin P.p) : Rat :=
  let vstar := P.xtVec (P.res βstar)
  match P.gKind g with
  | .bwen => 0
  | .elitist =>
    if 0 < P.gWeight g then
      let cap := P.gWeight g * rangeSum (P.g0 g) (P.g1 g) (fun k => (βstar k).abs)
      if 0 < βstar j then cap
      else if βstar j < 0 then -cap
      else ratClamp (-cap) cap (vstar j)
    else 0
  | .groupSgl =>
    if 0 < P.gWeight g then
      if 0 < sStar g then (P.gWeight g / sStar g) * βstar j
      else ratSoftAsym (P.lamPos j) (P.lamNeg j) (vstar j)
    else 0

/-- Linear primal-to-dual gap amplification factor `C_t2_dual` for Tier-2 (`ELITIST` + `GROUP_SGL`)
under `R : Tier2BlockRegime P` and strict complementarity margin `δ_sc > 0`. -/
def tier2DualGapAmp (P : UnifiedProb) (R : Tier2BlockRegime P) (δ_sc : Rat) : Rat :=
  let L_x := (P.n : Rat) * (P.p : Rat) * ratSq R.M_X
  let C_u := (P.p : Rat) * R.M_w + 4 * R.M_w / δ_sc
  let C_w := 2 * (L_x + ratSq C_u / R.ρMin)
  2 + ((P.p : Rat) * R.M_w + 2 * R.M_w / δ_sc) / R.ρMin + C_w / R.ρMin

/-- Computable primal error threshold `ε_dual` so that BOTH:
1. `‖β - β*‖₂ ≤ δ_sc / 2` (active-sign & active-group-norm identification),
2. `‖β - β*‖₂` small enough that strictly inactive Elitist coords & SGL blocks stay strictly inside
   the soft-thresholding deadzone during the final block cycle, AND
3. `tier2DualGapAmp * ε_dual ≤ tol / 4`! -/
def tier2PrimalTargetForDual (P : UnifiedProb) (R : Tier2BlockRegime P)
    (δ_sc tol : Rat) : Rat :=
  let amp := tier2DualGapAmp P R δ_sc
  let e1 := tol / (4 * amp)
  let e2 := (R.ρMin / 8) * ratSq (δ_sc / 2)
  let L_dead := 2 * ((P.n : Rat) * (P.p : Rat) * ratSq R.M_X + (P.p : Rat) * R.M_w + 1)
  let e3 := (R.ρMin / 8) * ratSq (δ_sc / (4 * L_dead))
  min e1 (min e2 e3)

end

/-! ## 2. Pure 1D Conjugate & Exact Cancellation Lemmas (`<= std3`) -/

private theorem rat_div_mul_cancel_t2 {a b : Rat} (hb : b ≠ 0) : a / b * b = a := by grind

private theorem rat_mul_div_cancel_t2 {a b : Rat} (hb : b ≠ 0) : a * b / b = a := by grind

private theorem rat_eq_of_mul_eq_t2 {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  grind

private theorem rangeSum_sub_t2 {p : Nat} (g0 g1 : Nat) (f h : Fin p → Rat) :
    rangeSum g0 g1 (fun j => f j - h j) = rangeSum g0 g1 f - rangeSum g0 g1 h := by
  unfold rangeSum; rw [← finSum_sub]
  exact finSum_congr fun j => by split <;> grind

private theorem rangeSum_mul_left_t2 {p : Nat} (g0 g1 : Nat) (c : Rat) (f : Fin p → Rat) :
    rangeSum g0 g1 (fun j => c * f j) = c * rangeSum g0 g1 f := by
  unfold rangeSum; rw [← finSum_mul_left]
  exact finSum_congr fun j => by split <;> grind

private theorem rangeSum_cs_t2 {p : Nat} (g0 g1 : Nat) (u v : Fin p → Rat) :
    ratSq (rangeSum g0 g1 (fun j => u j * v j)) ≤
      rangeSum g0 g1 (fun j => ratSq (u j)) * rangeSum g0 g1 (fun j => ratSq (v j)) := by
  have h := cauchy_schwarz_sq
    (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then u j else 0)
    (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then v j else 0)
  have hd : dot (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then u j else 0)
      (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then v j else 0) =
      rangeSum g0 g1 (fun j => u j * v j) := by
    unfold dot rangeSum; exact finSum_congr fun j => by split <;> grind
  have h1 : normSq (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then u j else 0) =
      rangeSum g0 g1 (fun j => ratSq (u j)) := by
    unfold normSq rangeSum; refine finSum_congr fun j => ?_
    dsimp only; split
    · rfl
    · unfold ratSq; grind
  have h2 : normSq (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then v j else 0) =
      rangeSum g0 g1 (fun j => ratSq (v j)) := by
    unfold normSq rangeSum; refine finSum_congr fun j => ?_
    dsimp only; split
    · rfl
    · unfold ratSq; grind
  rw [hd, h1, h2] at h; exact h

private theorem rangeSum_le_single_t2 {p g0 g1 : Nat} {f : Fin p → Rat}
    (hnn : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → 0 ≤ f j)
    {j : Fin p} (hj0 : g0 ≤ j.val) (hj1 : j.val < g1) :
    f j ≤ rangeSum g0 g1 f := by
  unfold rangeSum
  have hle := finSum_le_of_nonneg_single (n := p)
    (f := fun k => if g0 ≤ k.val ∧ k.val < g1 then f k else 0)
    (fun k => by by_cases hr : g0 ≤ k.val ∧ k.val < g1 <;> simp [hr, hnn]) j
  simpa [hj0, hj1] using hle

private theorem rat_min_le_left_t2 (a b : Rat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a; split <;> grind

private theorem rat_min_le_right_t2 (a b : Rat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b; split <;> grind

private theorem rat_lt_min_t2 {a b c : Rat} (h1 : c < a) (h2 : c < b) : c < min a b := by
  change c < (if a ≤ b then a else b); split <;> grind

private theorem partition_unique_block_t2 (m : Nat) (ptr : Fin (m + 1) → Nat)
    (hmono : ∀ g : Fin m, ptr g.castSucc < ptr g.succ)
    (k : Nat) (hk0 : ptr ⟨0, Nat.zero_lt_succ m⟩ ≤ k) (hkm : k < ptr ⟨m, Nat.lt_succ_self m⟩) :
    ∃ g : Fin m, ptr g.castSucc ≤ k ∧ k < ptr g.succ ∧
      ∀ g' : Fin m, ptr g'.castSucc ≤ k ∧ k < ptr g'.succ → g' = g := by
  have hptr_mono : ∀ {a b : Fin (m + 1)}, a.val ≤ b.val → ptr a ≤ ptr b := by
    intro a b hab
    have aux : ∀ d i : Nat, (hi : i + d < m + 1) →
        ptr ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i d) hi⟩ ≤ ptr ⟨i + d, hi⟩ := by
      intro d; induction d with
      | zero => intro i _; exact Nat.le_refl _
      | succ d ih =>
        intro i hi
        exact Nat.le_trans (ih i (Nat.lt_of_succ_lt hi))
          (Nat.le_of_lt (hmono ⟨i + d, Nat.lt_of_succ_lt_succ hi⟩))
    have h1 : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
    have h := aux (b.val - a.val) a.val (h1.symm ▸ b.isLt)
    have heq : (⟨a.val + (b.val - a.val), h1.symm ▸ b.isLt⟩ : Fin (m + 1)) = b := Fin.ext h1
    rwa [heq] at h
  have hex : ∀ r : Nat, (hr : r ≤ m) → k < ptr ⟨r, Nat.lt_succ_of_le hr⟩ →
      ∃ g : Fin m, g.val < r ∧ ptr g.castSucc ≤ k ∧ k < ptr g.succ := by
    intro r; induction r with
    | zero => intro _ hlt; omega
    | succ r ih =>
      intro hr hlt
      by_cases hp : k < ptr ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩
      · obtain ⟨g, hg, h0, h1⟩ := ih (Nat.le_of_succ_le hr) hp
        exact ⟨g, Nat.lt_succ_of_lt hg, h0, h1⟩
      · exact ⟨⟨r, hr⟩, Nat.lt_succ_self _, Nat.le_of_not_lt hp, hlt⟩
  obtain ⟨g, _, h0, h1⟩ := hex m (Nat.le_refl m) hkm
  refine ⟨g, h0, h1, fun g' ⟨h0', h1'⟩ => ?_⟩
  apply Fin.ext
  by_cases hlt : g'.val < g.val
  · have := hptr_mono (a := g'.succ) (b := g.castSucc) (by simp; omega); omega
  · by_cases hgt : g.val < g'.val
    · have := hptr_mono (a := g.succ) (b := g'.castSucc) (by simp; omega); omega
    · omega

private theorem rat_le_of_sq_le_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ratSq a ≤ ratSq b) : a ≤ b :=
  rat_le_of_sq_le ha hb h

private theorem rat_mul_le_mul_t2 {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 hc) (Rat.mul_le_mul_of_nonneg_left h2 hb)

private theorem rat_abs_div_pos_t2 {a b : Rat} (hb : 0 < b) : (a / b).abs = a.abs / b := by
  rw [rat_abs_eq (a / b), rat_abs_eq a]
  by_cases ha : 0 ≤ a
  · have hq : 0 ≤ a / b := rat_div_nonneg ha hb
    simp [ha, hq]
  · have hq : ¬(0 ≤ a / b) := by
      intro h; have := Rat.mul_nonneg h (Rat.le_of_lt hb); grind
    simp [ha, hq]; grind

public section

theorem optClamp_boxFeas {lo hi : Option Rat} (hbox : optBoundLe lo hi = true) (x : Rat) :
    loSat lo (optClamp lo hi x) ∧ hiSat hi (optClamp lo hi x) :=
  optClamp_sat hbox x

private theorem ratSoftAsym_opt_quad {lp ln ρ v z zstar : Rat}
    (hlp : 0 ≤ lp) (hln : 0 ≤ ln) (hρ : 0 < ρ)
    (hz : zstar = ratSoftAsym lp ln v / ρ) :
    v * z - (lp * ratPosPart z + ln * ratNegPart z + (ρ / 2) * ratSq z) ≤
      v * zstar - (lp * ratPosPart zstar + ln * ratNegPart zstar + (ρ / 2) * ratSq zstar) -
        (ρ / 2) * ratSq (z - zstar) := by
  have hne : ρ ≠ 0 := by grind
  have hmul : ρ * zstar = ratSoftAsym lp ln v := by
    rw [hz, Rat.mul_comm, rat_div_mul_cancel_t2 hne]
  have hdiff : (v * z - (ρ / 2) * ratSq z) - (v * zstar - (ρ / 2) * ratSq zstar) =
      (v - ρ * zstar) * (z - zstar) - (ρ / 2) * ratSq (z - zstar) := by
    unfold ratSq; grind
  have hsub : (v - ρ * zstar) * (z - zstar) ≤
      (lp * ratPosPart z + ln * ratNegPart z) -
      (lp * ratPosPart zstar + ln * ratNegPart zstar) := by
    rw [hmul]; unfold ratSoftAsym
    by_cases h1 : lp < v
    · simp only [h1, ↓reduceIte]
      have hzpos : 0 ≤ zstar := by
        rw [hz]; unfold ratSoftAsym; simp only [h1, ↓reduceIte]; exact rat_div_nonneg (by grind) hρ
      have hpos_s : ratPosPart zstar = zstar := by unfold ratPosPart; simp [hzpos]
      have hneg_s : ratNegPart zstar = 0 := by
        unfold ratNegPart; by_cases h0 : zstar ≤ 0 <;> simp [h0] <;> grind
      rw [hpos_s, hneg_s]
      unfold ratPosPart ratNegPart
      by_cases hz0 : 0 ≤ z
      · by_cases hzl : z ≤ 0
        · have hzEq : z = 0 := by grind
          rw [hzEq]; simp only [Rat.le_refl, ↓reduceIte]; grind
        · simp only [hz0, hzl, ↓reduceIte]; grind
      · have hzl : z ≤ 0 := by grind
        simp only [hz0, hzl, ↓reduceIte]
        have := Rat.mul_nonneg (by grind : 0 ≤ lp + ln) (by grind : 0 ≤ -z)
        grind
    · by_cases h2 : v < -ln
      · simp only [h1, h2, ↓reduceIte]
        have hzneg : zstar ≤ 0 := by
          have : 0 ≤ -(v + ln) / ρ := rat_div_nonneg (by grind) hρ
          rw [hz]; unfold ratSoftAsym; simp only [h1, h2, ↓reduceIte]; grind
        have hpos_s : ratPosPart zstar = 0 := by
          unfold ratPosPart; by_cases h0 : 0 ≤ zstar <;> simp [h0] <;> grind
        have hneg_s : ratNegPart zstar = -zstar := by unfold ratNegPart; simp [hzneg]
        rw [hpos_s, hneg_s]
        unfold ratPosPart ratNegPart
        by_cases hz0 : 0 ≤ z
        · by_cases hzl : z ≤ 0
          · have hzEq : z = 0 := by grind
            rw [hzEq]; simp only [Rat.le_refl, ↓reduceIte]; grind
          · simp only [hz0, hzl, ↓reduceIte]
            have := Rat.mul_nonneg (by grind : 0 ≤ lp + ln) hz0
            grind
        · have hzl : z ≤ 0 := by grind
          simp only [hz0, hzl, ↓reduceIte]; grind
      · simp only [h1, h2, ↓reduceIte]
        have hz0 : zstar = 0 := by rw [hz]; unfold ratSoftAsym; simp [h1, h2]; grind
        rw [hz0]; unfold ratPosPart ratNegPart
        by_cases hzp : 0 ≤ z
        · by_cases hzn : z ≤ 0
          · have hzEq : z = 0 := by grind
            rw [hzEq]; simp only [Rat.le_refl, ↓reduceIte]; grind
          · simp only [hzp, hzn, ↓reduceIte, Rat.le_refl]
            have := Rat.mul_le_mul_of_nonneg_right (by grind : v ≤ lp) hzp; grind
        · have hzn : z ≤ 0 := by grind
          simp only [hzp, hzn, ↓reduceIte, Rat.le_refl]
          have := Rat.mul_le_mul_of_nonneg_right (by grind : -ln ≤ v) (by grind : 0 ≤ -z); grind
  grind

/-- Exact strong concavity of `v * z - penCoord j z` around its box-clamped maximizer
`z* = optClamp (P.lo j) (P.hi j) (ratSoftAsym / P.rho j)`. -/
public theorem UnifiedProb.optConjCoord_strong_max (P : UnifiedProb) (j : Fin P.p) (v : Rat)
    (hρ : 0 < P.rho j) {z : Rat} (hlo : loSat (P.lo j) z) (hhi : hiSat (P.hi j) z) :
    let zstar := optClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) v / P.rho j)
    v * z - P.penCoord j z ≤
      v * zstar - P.penCoord j zstar - (P.rho j / 2) * ratSq (z - zstar) := by
  intro zstar
  let u := ratSoftAsym (P.lamPos j) (P.lamNeg j) v / P.rho j
  have hu := ratSoftAsym_opt_quad (P.hlamPos j) (P.hlamNeg j) hρ (v := v) (z := z) rfl
  -- Check 3 clamping cases: `zstar = u`, `zstar = l` (`u < l ≤ z`), `zstar = h` (`z ≤ h < u`)
  have hcases : zstar = u ∨ (u < zstar ∧ zstar ≤ z) ∨ (z ≤ zstar ∧ zstar < u) := by
    dsimp only [zstar, u]; unfold optClamp
    cases hloE : P.lo j with
    | none =>
      cases hhiE : P.hi j with
      | none => exact Or.inl rfl
      | some h =>
        rw [hhiE] at hhi; dsimp only; split
        · exact Or.inr (Or.inr ⟨hhi, by grind⟩)
        · exact Or.inl rfl
    | some l =>
      rw [hloE] at hlo; dsimp only [loSat] at hlo
      cases hhiE : P.hi j with
      | none =>
        dsimp only; split
        · exact Or.inr (Or.inl ⟨by grind, hlo⟩)
        · exact Or.inl rfl
      | some h =>
        rw [hhiE] at hhi; dsimp only [hiSat] at hhi
        have hboxLH : l ≤ h := by
          have hb := P.hbox j; rw [hloE, hhiE] at hb
          exact of_decide_eq_true hb
        dsimp only; split
        · split
          · exact Or.inr (Or.inr ⟨hhi, by grind⟩)
          · exact Or.inr (Or.inl ⟨by grind, hlo⟩)
        · split
          · exact Or.inr (Or.inr ⟨hhi, by grind⟩)
          · exact Or.inl rfl
  rcases hcases with heq | ⟨hult, hle⟩ | ⟨hle, hgt⟩
  · rw [heq]; exact hu
  · -- `u < zstar ≤ z`: `f(t) = v*t - penCoord(t)` concave with `f(u) ≥ f(zstar) + (ρ/2)(zstar-u)²`
    -- Express `zstar = (1 - t) u + t z` with `t = (zstar - u) / (z - u) ∈ (0, 1]`!
    by_cases hzeq : z = zstar
    · rw [hzeq]; unfold ratSq; grind
    · have hdz : 0 < z - u := by grind
      have ht0 : 0 < (zstar - u) / (z - u) := rat_div_pos (by grind) hdz
      have ht1 : (zstar - u) / (z - u) ≤ 1 := (rat_div_le_iff hdz).mpr (by grind)
      let t := (zstar - u) / (z - u)
      have hne : z - u ≠ 0 := by grind
      have hzstar_eq : zstar = (1 - t) * u + t * z := by dsimp only [t]; grind
      have hpen_conv : P.penCoord j zstar ≤ (1 - t) * P.penCoord j u + t * P.penCoord j z -
          (P.rho j / 2) * t * (1 - t) * ratSq (z - u) := by
        rw [hzstar_eq]; unfold UnifiedProb.penCoord
        have hpos : ratPosPart ((1 - t) * u + t * z) ≤
            (1 - t) * ratPosPart u + t * ratPosPart z := by
          unfold ratPosPart
          have h1 : 0 ≤ 1 - t := by grind
          have h2 : 0 ≤ t := Rat.le_of_lt ht0
          by_cases hu0 : 0 ≤ u <;> by_cases hz0 : 0 ≤ z
          · have hc : 0 ≤ (1 - t) * u + t * z :=
              Rat.add_nonneg (Rat.mul_nonneg h1 hu0) (Rat.mul_nonneg h2 hz0)
            simp [hc, hu0, hz0]
          · have h1m := Rat.mul_nonneg h1 hu0
            have h2m : t * z ≤ 0 := by have := Rat.mul_nonneg h2 (by grind : 0 ≤ -z); grind
            by_cases hc : 0 ≤ (1 - t) * u + t * z <;> simp [hc, hu0, hz0] <;> grind
          · have h1m : (1 - t) * u ≤ 0 := by have := Rat.mul_nonneg h1 (by grind : 0 ≤ -u); grind
            have h2m := Rat.mul_nonneg h2 hz0
            by_cases hc : 0 ≤ (1 - t) * u + t * z <;> simp [hc, hu0, hz0] <;> grind
          · have h1m : (1 - t) * u ≤ 0 := by have := Rat.mul_nonneg h1 (by grind : 0 ≤ -u); grind
            have h2m : t * z ≤ 0 := by have := Rat.mul_nonneg h2 (by grind : 0 ≤ -z); grind
            by_cases hc : 0 ≤ (1 - t) * u + t * z <;> simp [hc, hu0, hz0] <;> grind
        have hneg : ratNegPart ((1 - t) * u + t * z) ≤
            (1 - t) * ratNegPart u + t * ratNegPart z := by
          unfold ratNegPart
          have h1 : 0 ≤ 1 - t := by grind
          have h2 : 0 ≤ t := Rat.le_of_lt ht0
          by_cases hu0 : u ≤ 0 <;> by_cases hz0 : z ≤ 0
          · have hc : (1 - t) * u + t * z ≤ 0 := by
              have := Rat.mul_nonneg h1 (by grind : 0 ≤ -u)
              have := Rat.mul_nonneg h2 (by grind : 0 ≤ -z); grind
            simp [hc, hu0, hz0]; grind
          · have h1m : 0 ≤ (1 - t) * (-u) := Rat.mul_nonneg h1 (by grind)
            have h2m : 0 ≤ t * z := Rat.mul_nonneg h2 (by grind)
            by_cases hc : (1 - t) * u + t * z ≤ 0 <;> simp [hc, hu0, hz0] <;> grind
          · have h1m : 0 ≤ (1 - t) * u := Rat.mul_nonneg h1 (by grind)
            have h2m : 0 ≤ t * (-z) := Rat.mul_nonneg h2 (by grind)
            by_cases hc : (1 - t) * u + t * z ≤ 0 <;> simp [hc, hu0, hz0] <;> grind
          · have h1m : 0 ≤ (1 - t) * u := Rat.mul_nonneg h1 (by grind)
            have h2m : 0 ≤ t * z := Rat.mul_nonneg h2 (by grind)
            by_cases hc : (1 - t) * u + t * z ≤ 0 <;> simp [hc, hu0, hz0] <;> grind
        have hsq : ratSq ((1 - t) * u + t * z) =
            (1 - t) * ratSq u + t * ratSq z - t * (1 - t) * ratSq (z - u) := by
          unfold ratSq; grind
        have hlp := Rat.mul_le_mul_of_nonneg_left hpos (P.hlamPos j)
        have hln := Rat.mul_le_mul_of_nonneg_left hneg (P.hlamNeg j)
        rw [hsq]; grind
      have hfu := ratSoftAsym_opt_quad (P.hlamPos j) (P.hlamNeg j) hρ (v := v) (z := zstar) rfl
      -- Combine `f(zstar) ≥ (1-t) f(u) + t f(z) + (ρ/2) t(1-t)(z-u)²` and
      -- `f(u) ≥ f(zstar) + (ρ/2)(zstar-u)²`:
      -- `t(f(zstar)-f(z)) ≥ (ρ/2)[(1-t)(zstar-u)² + t(1-t)(z-u)²] = (ρ/2)t(z-zstar)² + ...`!
      have hfz : t * (v * z - P.penCoord j z) ≤
          t * (v * zstar - P.penCoord j zstar) -
            (P.rho j / 2) * ((1 - t) * ratSq (zstar - u) + t * (1 - t) * ratSq (z - u)) := by
        have h1mt : 0 ≤ 1 - t := by grind
        have hm := Rat.mul_le_mul_of_nonneg_left hfu h1mt
        have hlin : v * zstar = (1 - t) * (v * u) + t * (v * z) := by rw [hzstar_eq]; grind
        unfold UnifiedProb.penCoord at hpen_conv hfu ⊢; grind
      have hquad_ge : t * ratSq (z - zstar) ≤
          (1 - t) * ratSq (zstar - u) + t * (1 - t) * ratSq (z - u) := by
        have hzz : z - zstar = (1 - t) * (z - u) := by rw [hzstar_eq]; grind
        rw [hzz]
        have hsq1 : ratSq ((1 - t) * (z - u)) = ratSq (1 - t) * ratSq (z - u) := by
          unfold ratSq; grind
        rw [hsq1]
        have hnn1 : 0 ≤ (1 - t) * ratSq (zstar - u) :=
          Rat.mul_nonneg (by grind) (ratSq_nonneg _)
        have h1t : ratSq (1 - t) ≤ 1 - t := by
          unfold ratSq; have := Rat.mul_le_mul_of_nonneg_left (by grind : 1 - t ≤ 1)
            (by grind : 0 ≤ 1 - t); grind
        have h2 := Rat.mul_le_mul_of_nonneg_right h1t (ratSq_nonneg (z - u))
        have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt ht0)
        grind
      have hmul := Rat.mul_le_mul_of_nonneg_left hquad_ge
        (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2))
      have hlt : t * (v * z - P.penCoord j z) ≤
          t * (v * zstar - P.penCoord j zstar - (P.rho j / 2) * ratSq (z - zstar)) := by grind
      have hdiv := rat_div_le_div_of_nonneg_right hlt ht0
      have htne : t ≠ 0 := by grind
      rw [Rat.mul_comm t, Rat.mul_comm t, rat_mul_div_cancel_t2 htne,
        rat_mul_div_cancel_t2 htne] at hdiv
      exact hdiv
  · -- Symmetric case `z ≤ zstar < u`
    by_cases hzeq : z = zstar
    · rw [hzeq]; unfold ratSq; grind
    · have hdz : 0 < u - z := by grind
      have ht0 : 0 < (u - zstar) / (u - z) := rat_div_pos (by grind) hdz
      have ht1 : (u - zstar) / (u - z) ≤ 1 := (rat_div_le_iff hdz).mpr (by grind)
      let t := (u - zstar) / (u - z)
      have hne : u - z ≠ 0 := by grind
      have hzstar_eq : zstar = (1 - t) * u + t * z := by dsimp only [t]; grind
      have hpen_conv : P.penCoord j zstar ≤ (1 - t) * P.penCoord j u + t * P.penCoord j z -
          (P.rho j / 2) * t * (1 - t) * ratSq (z - u) := by
        rw [hzstar_eq]; unfold UnifiedProb.penCoord
        have hpos : ratPosPart ((1 - t) * u + t * z) ≤
            (1 - t) * ratPosPart u + t * ratPosPart z := by
          unfold ratPosPart
          have h1 : 0 ≤ 1 - t := by grind
          have h2 : 0 ≤ t := Rat.le_of_lt ht0
          by_cases hu0 : 0 ≤ u <;> by_cases hz0 : 0 ≤ z
          · have hc : 0 ≤ (1 - t) * u + t * z :=
              Rat.add_nonneg (Rat.mul_nonneg h1 hu0) (Rat.mul_nonneg h2 hz0)
            simp [hc, hu0, hz0]
          · have h1m := Rat.mul_nonneg h1 hu0
            have h2m : t * z ≤ 0 := by have := Rat.mul_nonneg h2 (by grind : 0 ≤ -z); grind
            by_cases hc : 0 ≤ (1 - t) * u + t * z <;> simp [hc, hu0, hz0] <;> grind
          · have h1m : (1 - t) * u ≤ 0 := by have := Rat.mul_nonneg h1 (by grind : 0 ≤ -u); grind
            have h2m := Rat.mul_nonneg h2 hz0
            by_cases hc : 0 ≤ (1 - t) * u + t * z <;> simp [hc, hu0, hz0] <;> grind
          · have h1m : (1 - t) * u ≤ 0 := by have := Rat.mul_nonneg h1 (by grind : 0 ≤ -u); grind
            have h2m : t * z ≤ 0 := by have := Rat.mul_nonneg h2 (by grind : 0 ≤ -z); grind
            by_cases hc : 0 ≤ (1 - t) * u + t * z <;> simp [hc, hu0, hz0] <;> grind
        have hneg : ratNegPart ((1 - t) * u + t * z) ≤
            (1 - t) * ratNegPart u + t * ratNegPart z := by
          unfold ratNegPart
          have h1 : 0 ≤ 1 - t := by grind
          have h2 : 0 ≤ t := Rat.le_of_lt ht0
          by_cases hu0 : u ≤ 0 <;> by_cases hz0 : z ≤ 0
          · have hc : (1 - t) * u + t * z ≤ 0 := by
              have := Rat.mul_nonneg h1 (by grind : 0 ≤ -u)
              have := Rat.mul_nonneg h2 (by grind : 0 ≤ -z); grind
            simp [hc, hu0, hz0]; grind
          · have h1m : 0 ≤ (1 - t) * (-u) := Rat.mul_nonneg h1 (by grind)
            have h2m : 0 ≤ t * z := Rat.mul_nonneg h2 (by grind)
            by_cases hc : (1 - t) * u + t * z ≤ 0 <;> simp [hc, hu0, hz0] <;> grind
          · have h1m : 0 ≤ (1 - t) * u := Rat.mul_nonneg h1 (by grind)
            have h2m : 0 ≤ t * (-z) := Rat.mul_nonneg h2 (by grind)
            by_cases hc : (1 - t) * u + t * z ≤ 0 <;> simp [hc, hu0, hz0] <;> grind
          · have h1m : 0 ≤ (1 - t) * u := Rat.mul_nonneg h1 (by grind)
            have h2m : 0 ≤ t * z := Rat.mul_nonneg h2 (by grind)
            by_cases hc : (1 - t) * u + t * z ≤ 0 <;> simp [hc, hu0, hz0] <;> grind
        have hsq : ratSq ((1 - t) * u + t * z) =
            (1 - t) * ratSq u + t * ratSq z - t * (1 - t) * ratSq (z - u) := by
          unfold ratSq; grind
        have hlp := Rat.mul_le_mul_of_nonneg_left hpos (P.hlamPos j)
        have hln := Rat.mul_le_mul_of_nonneg_left hneg (P.hlamNeg j)
        rw [hsq]; grind
      have hfu := ratSoftAsym_opt_quad (P.hlamPos j) (P.hlamNeg j) hρ (v := v) (z := zstar) rfl
      have hfz : t * (v * z - P.penCoord j z) ≤
          t * (v * zstar - P.penCoord j zstar) -
            (P.rho j / 2) * ((1 - t) * ratSq (zstar - u) + t * (1 - t) * ratSq (z - u)) := by
        have h1mt : 0 ≤ 1 - t := by grind
        have hm := Rat.mul_le_mul_of_nonneg_left hfu h1mt
        have hlin : v * zstar = (1 - t) * (v * u) + t * (v * z) := by rw [hzstar_eq]; grind
        unfold UnifiedProb.penCoord at hpen_conv hfu ⊢; grind
      have hquad_ge : t * ratSq (z - zstar) ≤
          (1 - t) * ratSq (zstar - u) + t * (1 - t) * ratSq (z - u) := by
        have hzz : z - zstar = (1 - t) * (z - u) := by rw [hzstar_eq]; grind
        rw [hzz]
        have hsq1 : ratSq ((1 - t) * (z - u)) = ratSq (1 - t) * ratSq (z - u) := by
          unfold ratSq; grind
        rw [hsq1]
        have hnn1 : 0 ≤ (1 - t) * ratSq (zstar - u) :=
          Rat.mul_nonneg (by grind) (ratSq_nonneg _)
        have h1t : ratSq (1 - t) ≤ 1 - t := by
          unfold ratSq; have := Rat.mul_le_mul_of_nonneg_left (by grind : 1 - t ≤ 1)
            (by grind : 0 ≤ 1 - t); grind
        have h2 := Rat.mul_le_mul_of_nonneg_right h1t (ratSq_nonneg (z - u))
        have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt ht0)
        grind
      have hmul := Rat.mul_le_mul_of_nonneg_left hquad_ge
        (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2))
      have hlt : t * (v * z - P.penCoord j z) ≤
          t * (v * zstar - P.penCoord j zstar - (P.rho j / 2) * ratSq (z - zstar)) := by grind
      have hdiv := rat_div_le_div_of_nonneg_right hlt ht0
      have htne : t ≠ 0 := by grind
      rw [Rat.mul_comm t, Rat.mul_comm t, rat_mul_div_cancel_t2 htne,
        rat_mul_div_cancel_t2 htne] at hdiv
      exact hdiv

/-- **3-Line Strong-Concavity Conjugate Perturbation Identity (`<= std3`):**
If `z*` maximizes `w* * z - penCoord j z` over `[lo j, hi j]`, then for EVERY `w : Rat`:
`P.optConjCoord j w - (w* * z* - P.penCoord j z*) - z* * (w - w*) ≤ (w - w*)² / (2 * P.rho j)`! -/
public theorem UnifiedProb.optConjCoord_quad_perturb (P : UnifiedProb) (j : Fin P.p)
    (hρ : 0 < P.rho j) {zstar wstar w : Rat}
    (hmax : ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      wstar * z - P.penCoord j z ≤
        wstar * zstar - P.penCoord j zstar - (P.rho j / 2) * ratSq (z - zstar)) :
    P.optConjCoord j w - (wstar * zstar - P.penCoord j zstar) - zstar * (w - wstar) ≤
      ratSq (w - wstar) / (2 * P.rho j) := by
  unfold UnifiedProb.optConjCoord
  let z := optClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) w / P.rho j)
  have hz : loSat (P.lo j) z ∧ hiSat (P.hi j) z := optClamp_boxFeas (P.hbox j) _
  have h1 := hmax z hz.1 hz.2
  have hcsq : (w - wstar) * (z - zstar) - (P.rho j / 2) * ratSq (z - zstar) ≤
      ratSq (w - wstar) / (2 * P.rho j) := by
    have hsq : 0 ≤ ratSq ((w - wstar) - P.rho j * (z - zstar)) := ratSq_nonneg _
    have hdiv := rat_div_nonneg hsq (by grind : (0 : Rat) < 2 * P.rho j)
    have hne : 2 * P.rho j ≠ 0 := by grind
    have hid : ratSq ((w - wstar) - P.rho j * (z - zstar)) / (2 * P.rho j) =
        ratSq (w - wstar) / (2 * P.rho j) -
          ((w - wstar) * (z - zstar) - (P.rho j / 2) * ratSq (z - zstar)) := by
      unfold ratSq; grind
    grind
  change (w * z - P.penCoord j z) - (wstar * zstar - P.penCoord j zstar) - zstar * (w - wstar) ≤ _
  grind

/-- **Exact Fit First-Order Cancellation Identity (`<= std3`):** -/
public theorem tier2_fit_cancellation (P : UnifiedProb) (βstar : RVec P.p) (θ : RVec P.n) :
    let θstar := P.res βstar
    (1 / 2) * normSq θstar - (dot P.y θ - (1 / 2) * normSq θ) +
      finSum (fun j : Fin P.p => βstar j * P.xtVec θ j) =
      (1 / 2) * normSq (vecSub θ θstar) := by
  intro θstar
  have hadj : finSum (fun j : Fin P.p => βstar j * P.xtVec θ j) =
      dot (P.matVec βstar) θ := by
    unfold UnifiedProb.matVec UnifiedProb.xtVec UnifiedProb.col dot
    have h1 : finSum (fun i : Fin P.n => finSum (fun j : Fin P.p => P.X i j * βstar j) * θ i) =
        finSum (fun i : Fin P.n => finSum (fun j : Fin P.p => P.X i j * βstar j * θ i)) :=
      finSum_congr fun i => by
        rw [Rat.mul_comm, ← finSum_mul_left]; exact finSum_congr fun j => by grind
    rw [h1, finSum_swap]
    refine finSum_congr fun j => ?_
    rw [← finSum_mul_left]
    exact finSum_congr fun i => by grind
  rw [hadj]
  unfold dot normSq vecSub
  have hres : ∀ i : Fin P.n, P.matVec βstar i = P.y i - θstar i := fun i => by
    dsimp only [θstar]; unfold UnifiedProb.res vecSub; grind
  have hc : finSum (fun i : Fin P.n => P.matVec βstar i * θ i) =
      finSum (fun i : Fin P.n => (P.y i - θstar i) * θ i) :=
    finSum_congr fun i => by rw [hres i]
  rw [hc]
  have hcomb : (1 / 2) * finSum (fun i => ratSq (θstar i)) -
      (finSum (fun i => P.y i * θ i) - (1 / 2) * finSum (fun i => ratSq (θ i))) +
      finSum (fun i => (P.y i - θstar i) * θ i) =
      (1 / 2) * finSum (fun i => ratSq (θ i - θstar i)) := by
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left]
    have hsub1 : finSum (fun i => P.y i * θ i) - finSum (fun i => (1 / 2) * ratSq (θ i)) =
        finSum (fun i => P.y i * θ i - (1 / 2) * ratSq (θ i)) := (finSum_sub _ _).symm
    rw [hsub1, ← finSum_sub, ← finSum_add]
    exact finSum_congr fun i => by unfold ratSq; grind
  exact hcomb

/-- **Exact Elitist Block First-Order Cancellation Identity (`<= std3`):** -/
public theorem tier2_elitist_cancellation {gw cap capStar l1Star : Rat}
    (hgw : 0 < gw) (hcapS : capStar = gw * l1Star) :
    (gw / 2) * ratSq l1Star + ratSq cap / (2 * gw) - cap * l1Star =
      ratSq (cap - capStar) / (2 * gw) := by
  have hne : 2 * gw ≠ 0 := by grind
  rw [hcapS]; unfold ratSq; grind

/-- **Exact Group-SGL Active Block First-Order Cancellation Inequality (`<= std3`):**
For `u_g = (gw / s) * β_g` with `‖β_g‖₂ = s > 0`, `‖β*_g‖₂ = s*`:
`gw * s* - (gw / s) * ⟨β*_g, β_g⟩ ≤ (gw / (2 * s)) * ‖β_g - β*_g‖₂²`! -/
public theorem tier2_sgl_active_cancellation {p g0 g1 : Nat} {gw s sStar : Rat}
    {β βstar : RVec p} (hgw : 0 ≤ gw) (hsPos : 0 < s)
    (hβSq : rangeSum g0 g1 (fun j => ratSq (β j)) = ratSq s)
    (hstarSq : rangeSum g0 g1 (fun j => ratSq (βstar j)) = ratSq sStar) :
    gw * sStar - (gw / s) * rangeSum g0 g1 (fun j => βstar j * β j) ≤
      (gw / (2 * s)) * rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) := by
  have h2s : 0 < 2 * s := by grind
  have hexp : rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) =
      ratSq s + ratSq sStar - 2 * rangeSum g0 g1 (fun j => βstar j * β j) := by
    have h1 : rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) =
        rangeSum g0 g1 (fun j => ratSq (β j)) + rangeSum g0 g1 (fun j => ratSq (βstar j)) -
        2 * rangeSum g0 g1 (fun j => βstar j * β j) := by
      rw [← rangeSum_mul_left_t2, ← rangeSum_add, ← rangeSum_sub_t2]
      exact rangeSum_congr fun j _ _ => by unfold ratSq; grind
    rw [h1, hβSq, hstarSq]
  rw [hexp]
  have hamgm : 2 * s * sStar ≤ ratSq s + ratSq sStar := by
    have := ratSq_nonneg (s - sStar); unfold ratSq at this ⊢; grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hamgm (rat_div_nonneg hgw h2s)
  have hc1 : (gw / (2 * s)) * (2 * s * sStar) = gw * sStar := by grind
  have hc2 : (gw / (2 * s)) * (2 * rangeSum g0 g1 (fun j => βstar j * β j)) =
      (gw / s) * rangeSum g0 g1 (fun j => βstar j * β j) := by grind
  grind

/-- **Active Group-SGL Unit-Direction Lipschitz Bound (`<= std3`):**
For `‖β_g‖₂ = s ≥ δ_sc / 2 > 0` and `‖β*_g‖₂ = s* ≥ δ_sc`:
`‖(gw / s) β_g - (gw / s*) β*_g‖₂² ≤ (4 * gw² / (δ_sc / 2)²) * ‖β_g - β*_g‖₂²`! -/
public theorem tier2_sgl_unit_dir_lipschitz {p g0 g1 : Nat} {gw s sStar m : Rat}
    {β βstar : RVec p} (_hgw : 0 ≤ gw) (hm : 0 < m) (hs : m ≤ s) (hsStar : m ≤ sStar)
    (hβSq : rangeSum g0 g1 (fun j => ratSq (β j)) = ratSq s)
    (hstarSq : rangeSum g0 g1 (fun j => ratSq (βstar j)) = ratSq sStar) :
    rangeSum g0 g1 (fun j => ratSq ((gw / s) * β j - (gw / sStar) * βstar j)) ≤
      (4 * ratSq gw / ratSq m) * rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) := by
  have hsPos : 0 < s := by grind
  have hsSPos : 0 < sStar := by grind
  have hdiff : ∀ j : Fin p,
      (gw / s) * β j - (gw / sStar) * βstar j =
        (gw / s) * (β j - βstar j) + (gw * (sStar - s) / (s * sStar)) * βstar j := fun j => by
    grind
  have hsq2 : rangeSum g0 g1 (fun j => ratSq ((gw / s) * β j - (gw / sStar) * βstar j)) ≤
      2 * ratSq (gw / s) * rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) +
      2 * ratSq (gw * (sStar - s) / (s * sStar)) * rangeSum g0 g1 (fun j => ratSq (βstar j)) := by
    rw [← rangeSum_mul_left_t2, ← rangeSum_mul_left_t2, ← rangeSum_add]
    refine rangeSum_le fun j _ _ => ?_
    rw [hdiff j]
    have h := ratSq_nonneg ((gw / s) * (β j - βstar j) -
      (gw * (sStar - s) / (s * sStar)) * βstar j)
    unfold ratSq at h ⊢; grind
  rw [hstarSq] at hsq2
  have htri : ratSq (sStar - s) ≤ rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) := by
    have hcs := rangeSum_cs_t2 g0 g1 β βstar
    rw [hβSq, hstarSq] at hcs
    have hdot_le : rangeSum g0 g1 (fun j => β j * βstar j) ≤ s * sStar := by
      have hsq : ratSq (rangeSum g0 g1 (fun j => β j * βstar j)) ≤ ratSq (s * sStar) := by
        unfold ratSq at hcs ⊢; grind
      exact Rat.le_trans (rat_le_abs _)
        (rat_le_of_sq_le_nn (rat_abs_nonneg _) (Rat.mul_nonneg (by grind) (by grind))
          (by rw [rat_abs_sq]; exact hsq))
    have hexp : rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) =
        ratSq s + ratSq sStar - 2 * rangeSum g0 g1 (fun j => β j * βstar j) := by
      rw [← hβSq, ← hstarSq, ← rangeSum_mul_left_t2, ← rangeSum_add, ← rangeSum_sub_t2]
      exact rangeSum_congr fun j _ _ => by unfold ratSq; grind
    rw [hexp]; unfold ratSq; grind
  have hterm2 : ratSq (gw * (sStar - s) / (s * sStar)) * ratSq sStar =
      ratSq (gw / s) * ratSq (sStar - s) := by
    unfold ratSq; grind
  have hle_s : ratSq (gw / s) ≤ ratSq gw / ratSq m := by
    have hmsq : 0 < ratSq m := rat_mul_pos hm hm
    have hssq : ratSq m ≤ ratSq s := by
      unfold ratSq; exact rat_mul_le_mul_t2 hs hs (by grind) (by grind)
    have h1 : ratSq (gw / s) * ratSq s = ratSq gw := by unfold ratSq; grind
    rw [rat_le_div_iff hmsq]
    have hm1 := Rat.mul_le_mul_of_nonneg_left hssq (ratSq_nonneg (gw / s)); grind
  have h2 := Rat.mul_le_mul_of_nonneg_left htri (ratSq_nonneg (gw / s))
  have h3 := Rat.mul_le_mul_of_nonneg_right hle_s
    (rangeSum_nonneg (p := p) (g0 := g0) (g1 := g1) (f := fun j => ratSq (β j - βstar j))
      fun _ _ _ => ratSq_nonneg _)
  grind

/-! ## 3. Exact Tier-2 KKT Stationarity & Infimal-Convolution Dual-Gap Bound (`<= std3`) -/

private theorem rat_quad_nonneg_implies_lin_nonneg {A B Δ : Rat} (hA : 0 ≤ A) (hΔ : 0 < Δ)
    (h : ∀ ε : Rat, 0 < ε → ε ≤ Δ → 0 ≤ A * ratSq ε + B * ε) : 0 ≤ B := by
  by_cases hB : 0 ≤ B
  · exact hB
  · exfalso
    have hBneg : 0 < -B := by grind
    have hden : 0 < 2 * (A + 1) := by grind
    let ε : Rat := min Δ ((-B) / (2 * (A + 1)))
    have hε0 : 0 < ε := rat_lt_min_t2 hΔ (rat_div_pos hBneg hden)
    have hεΔ : ε ≤ Δ := rat_min_le_left_t2 _ _
    have hεbd : ε ≤ (-B) / (2 * (A + 1)) := rat_min_le_right_t2 _ _
    have hq := h ε hε0 hεΔ
    have hAε : A * ε ≤ (-B) / 2 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_left hεbd hA
      have hm2 := Rat.mul_le_mul_of_nonneg_right (by grind : A ≤ A + 1)
        (rat_div_nonneg (Rat.le_of_lt hBneg) hden)
      have hc : (A + 1) * ((-B) / (2 * (A + 1))) = (-B) / 2 := by grind
      grind
    have hlt : A * ε + B < 0 := by grind
    have hprod : (A * ε + B) * ε < 0 := by
      have := rat_mul_pos (by grind : 0 < -(A * ε + B)) hε0; grind
    unfold ratSq at hq; grind

private theorem coord_pen_sub_of_lin_bounds (P : UnifiedProb) (j : Fin P.p)
    (_hρ : 0 < P.rho j) {zstar wstar : Rat}
    (_hlo : loSat (P.lo j) zstar) (_hhi : hiSat (P.hi j) zstar)
    (hRight : ∀ z : Rat, zstar < z → hiSat (P.hi j) z →
      0 ≤ (if 0 ≤ zstar then P.lamPos j else -P.lamNeg j) + P.rho j * zstar - wstar)
    (hLeft : ∀ z : Rat, z < zstar → loSat (P.lo j) z →
      0 ≤ wstar - ((if zstar ≤ 0 then -P.lamNeg j else P.lamPos j) + P.rho j * zstar)) :
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      wstar * z - P.penCoord j z ≤
        wstar * zstar - P.penCoord j zstar - (P.rho j / 2) * ratSq (z - zstar) := by
  intro z hloz hhiz
  by_cases heq : z = zstar
  · rw [heq]; unfold ratSq; grind
  · have hquad : (P.rho j / 2) * ratSq z - (P.rho j / 2) * ratSq zstar =
        P.rho j * zstar * (z - zstar) + (P.rho j / 2) * ratSq (z - zstar) := by
      unfold ratSq; grind
    by_cases hgt : zstar < z
    · have hr := hRight z hgt hhiz
      have hl1 : (if 0 ≤ zstar then P.lamPos j else -P.lamNeg j) * (z - zstar) ≤
          (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
          (P.lamPos j * ratPosPart zstar + P.lamNeg j * ratNegPart zstar) := by
        have hlp := P.hlamPos j; have hln := P.hlamNeg j
        unfold ratPosPart ratNegPart
        by_cases hs : 0 ≤ zstar
        · have hz0 : 0 ≤ z := by grind
          have hnz : ¬(z ≤ 0) := by grind
          by_cases hs0 : zstar ≤ 0
          · have : zstar = 0 := by grind
            subst this; simp [hz0, hnz]; grind
          · simp [hs, hs0, hz0, hnz]; grind
        · have hs0 : zstar ≤ 0 := by grind
          by_cases hz0 : 0 ≤ z
          · by_cases hzn : z ≤ 0
            · have : z = 0 := by grind
              subst this; simp [hs, hs0]; grind
            · simp only [hs, hs0, hz0, hzn, ↓reduceIte]
              have := Rat.mul_nonneg (by grind : 0 ≤ P.lamPos j + P.lamNeg j) hz0; grind
          · have hzn : z ≤ 0 := by grind
            simp [hs, hs0, hz0, hzn]; grind
      have hm := Rat.mul_le_mul_of_nonneg_right hr (by grind : 0 ≤ z - zstar)
      unfold UnifiedProb.penCoord; grind
    · have hlt : z < zstar := by grind
      have hl := hLeft z hlt hloz
      have hl1 : ((if zstar ≤ 0 then -P.lamNeg j else P.lamPos j)) * (z - zstar) ≤
          (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
          (P.lamPos j * ratPosPart zstar + P.lamNeg j * ratNegPart zstar) := by
        have hlp := P.hlamPos j; have hln := P.hlamNeg j
        unfold ratPosPart ratNegPart
        by_cases hs : zstar ≤ 0
        · have hzn : z ≤ 0 := by grind
          have hnz : ¬(0 ≤ z) := by grind
          by_cases hs0 : 0 ≤ zstar
          · have : zstar = 0 := by grind
            subst this; simp [hzn, hnz]; grind
          · simp [hs, hs0, hzn, hnz]; grind
        · have hs0 : 0 ≤ zstar := by grind
          by_cases hzn : z ≤ 0
          · by_cases hz0 : 0 ≤ z
            · have : z = 0 := by grind
              subst this; simp [hs, hs0]; grind
            · simp only [hs, hs0, hz0, hzn, ↓reduceIte]
              have := Rat.mul_nonneg (by grind : 0 ≤ P.lamPos j + P.lamNeg j) (by grind : 0 ≤ -z)
              grind
          · have hz0 : 0 ≤ z := by grind
            simp [hs, hs0, hz0, hzn]; grind
      have hm := Rat.mul_le_mul_of_nonneg_right hl (by grind : 0 ≤ zstar - z)
      unfold UnifiedProb.penCoord; grind

private theorem setCoord_res_rat (P : UnifiedProb) (β : RVec P.p) (j : Fin P.p) (z : Rat)
    (i : Fin P.n) :
    P.res (setCoord β j z) i = P.res β i - (z - β j) * P.X i j := by
  unfold UnifiedProb.res UnifiedProb.matVec vecSub
  have hd : finSum (fun k => P.X i k * setCoord β j z k) - finSum (fun k => P.X i k * β k) =
      P.X i j * z - P.X i j * β j := by
    rw [← finSum_sub]
    have hc : finSum (fun k => P.X i k * setCoord β j z k - P.X i k * β k) =
        finSum (fun k => if k = j then P.X i j * z - P.X i j * β j else 0) :=
      finSum_congr fun k => by unfold setCoord; by_cases h : k = j <;> simp [h] <;> grind
    rw [hc, finSum_ite_eq]
  grind

private theorem setCoord_fit_diff (P : UnifiedProb) (β : RVec P.p) (j : Fin P.p) (z : Rat) :
    (1 / 2) * normSq (P.res (setCoord β j z)) - (1 / 2) * normSq (P.res β) =
      (1 / 2) * normSq (P.col j) * ratSq (z - β j) - P.xtVec (P.res β) j * (z - β j) := by
  have hns : normSq (P.res (setCoord β j z)) - normSq (P.res β) =
      normSq (P.col j) * ratSq (z - β j) - 2 * P.xtVec (P.res β) j * (z - β j) := by
    unfold normSq UnifiedProb.xtVec UnifiedProb.col dot
    rw [← finSum_sub, Rat.mul_comm _ (ratSq (z - β j)), ← finSum_mul_left,
      Rat.mul_assoc 2, Rat.mul_comm (finSum _), ← Rat.mul_assoc, ← finSum_mul_left, ← finSum_sub]
    exact finSum_congr fun i => by rw [setCoord_res_rat P β j z i]; unfold ratSq; grind
  grind

private theorem penCoord_step_up_rat (P : UnifiedProb) (j : Fin P.p) {x ε : Rat} (hε : 0 < ε) :
    (0 ≤ x → P.penCoord j (x + ε) - P.penCoord j x =
      ε * (P.lamPos j + P.rho j * x) + (P.rho j / 2) * ratSq ε) ∧
    (x < 0 → ε ≤ -x → P.penCoord j (x + ε) - P.penCoord j x =
      ε * (-P.lamNeg j + P.rho j * x) + (P.rho j / 2) * ratSq ε) := by
  refine ⟨fun hx => ?_, fun hx hεx => ?_⟩
  · unfold UnifiedProb.penCoord ratPosPart ratNegPart
    have hxe : 0 ≤ x + ε := by grind
    have hnxe : ¬(x + ε ≤ 0) := by grind
    by_cases hx0 : x ≤ 0
    · have : x = 0 := by grind
      subst this; simp [hxe, hnxe]; unfold ratSq; grind
    · simp [hx, hx0, hxe, hnxe]; unfold ratSq; grind
  · unfold UnifiedProb.penCoord ratPosPart ratNegPart
    have hnx : ¬(0 ≤ x) := by grind
    have hxl : x ≤ 0 := by grind
    have hxel : x + ε ≤ 0 := by grind
    by_cases hxe : 0 ≤ x + ε
    · have : x + ε = 0 := by grind
      rw [this]; simp [hnx, hxl]; unfold ratSq; grind
    · simp [hnx, hxl, hxe, hxel]; unfold ratSq; grind

private theorem penCoord_step_dn_rat (P : UnifiedProb) (j : Fin P.p) {x ε : Rat} (hε : 0 < ε) :
    (0 < x → ε ≤ x → P.penCoord j (x - ε) - P.penCoord j x =
      -ε * (P.lamPos j + P.rho j * x) + (P.rho j / 2) * ratSq ε) ∧
    (x ≤ 0 → P.penCoord j (x - ε) - P.penCoord j x =
      -ε * (-P.lamNeg j + P.rho j * x) + (P.rho j / 2) * ratSq ε) := by
  refine ⟨fun hx hεx => ?_, fun hx => ?_⟩
  · unfold UnifiedProb.penCoord ratPosPart ratNegPart
    have hxp : 0 ≤ x := by grind
    have hnx : ¬(x ≤ 0) := by grind
    have hxe : 0 ≤ x - ε := by grind
    by_cases hxel : x - ε ≤ 0
    · have : x - ε = 0 := by grind
      rw [this]; simp [hxp, hnx]; unfold ratSq; grind
    · simp [hxp, hnx, hxe, hxel]; unfold ratSq; grind
  · unfold UnifiedProb.penCoord ratPosPart ratNegPart
    have hxe : x - ε ≤ 0 := by grind
    have hnxe : ¬(0 ≤ x - ε) := by grind
    by_cases hx0 : 0 ≤ x
    · have : x = 0 := by grind
      subst this; simp [hxe, hnxe]; unfold ratSq; grind
    · simp [hx, hx0, hxe, hnxe]; unfold ratSq; grind

/-- **Exact Tier-2 KKT Stationarity (`<= std3`):**
For ANY `UnifiedProb` with `∀ j, 0 < P.rho j` and `Tier2StrictComp P β* s* δ_sc`, EVERY
coordinate `j` in block `g` is the unique strongly-concave maximizer of
`(v* j - u* j) * z - P.penCoord j z` over `[lo j, hi j]` where `u* = tier2KktSplit P β* s* g`! -/
public theorem tier2_kkt_stationarity (P : UnifiedProb)
    (hρPos : ∀ j : Fin P.p, 0 < P.rho j)
    {βstar : RVec P.p} {sStar : Fin P.effNg → Rat} {δ_sc : Rat}
    (hsc : Tier2StrictComp P βstar sStar δ_sc)
    (g : Fin P.effNg) (j : Fin P.p) (hj0 : P.g0 g ≤ j.val) (hj1 : j.val < P.g1 g) :
    let vstar := P.xtVec (P.res βstar)
    let wstar := vstar j - tier2KktSplit P βstar sStar g j
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      wstar * z - P.penCoord j z ≤
        wstar * βstar j - P.penCoord j (βstar j) - (P.rho j / 2) * ratSq (z - βstar j) := by
  intro vstar wstar
  obtain ⟨hδPos, hbox, hnorm, hmin, hgrp⟩ := hsc
  have hzeroCase : (βstar j = 0 → -P.lamNeg j ≤ wstar → wstar ≤ P.lamPos j →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        wstar * z - P.penCoord j z ≤
          wstar * βstar j - P.penCoord j (βstar j) - (P.rho j / 2) * ratSq (z - βstar j)) := by
    intro h0 hloW hhiW z hloz hhiz
    have hsoft0 : ratSoftAsym (P.lamPos j) (P.lamNeg j) wstar = 0 := by
      unfold ratSoftAsym
      simp [show ¬(P.lamPos j < wstar) by grind, show ¬(wstar < -P.lamNeg j) by grind]
    have hcl0 : optClamp (P.lo j) (P.hi j)
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) wstar / P.rho j) = 0 := by
      rw [hsoft0, show (0 : Rat) / P.rho j = 0 by grind]
      have ⟨hlo0, hhi0⟩ := hbox j; rw [h0] at hlo0 hhi0
      cases hL : P.lo j <;> cases hH : P.hi j <;> rw [hL] at hlo0 <;> rw [hH] at hhi0
      · rfl
      · dsimp only [hiSat] at hhi0; unfold optClamp; dsimp only; split <;> grind
      · dsimp only [loSat] at hlo0; unfold optClamp; dsimp only; split <;> grind
      · dsimp only [loSat] at hlo0; dsimp only [hiSat] at hhi0; unfold optClamp; dsimp only; split
        · split <;> grind
        · split <;> grind
    have hmax := P.optConjCoord_strong_max j wstar (hρPos j) hloz hhiz
    rw [hcl0, ← h0] at hmax; exact hmax
  by_cases hEZ : P.gKind g = .elitist ∧ 0 < P.gWeight g ∧ βstar j = 0
  · obtain ⟨hk, hgw, h0⟩ := hEZ
    have hscj := (hgrp g).1 hk hgw j hj0 hj1
    rcases hscj with hge | ⟨_, hloV, hhiV⟩
    · rw [h0, show (0 : Rat).abs = 0 by decide] at hge; grind
    · have hcapNN : 0 ≤ P.gWeight g * rangeSum (P.g0 g) (P.g1 g) (fun k => (βstar k).abs) :=
        Rat.mul_nonneg (Rat.le_of_lt hgw) (rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _)
      have hlp := P.hlamPos j; have hln := P.hlamNeg j
      apply hzeroCase h0
      · dsimp only [wstar, tier2KktSplit]; rw [hk, ite_eq_left hgw, h0]
        simp only [show ¬((0 : Rat) < 0) by grind, ↓reduceIte]
        unfold ratClamp; split
        · grind
        · split <;> grind
      · dsimp only [wstar, tier2KktSplit]; rw [hk, ite_eq_left hgw, h0]
        simp only [show ¬((0 : Rat) < 0) by grind, ↓reduceIte]
        unfold ratClamp; split
        · grind
        · split <;> grind
  · by_cases hSZ : P.gKind g = .groupSgl ∧ 0 < P.gWeight g ∧ sStar g = 0
    · obtain ⟨hk, hgw, hs0⟩ := hSZ
      have hsq := ((hgrp g).2 hk hgw).1
      rw [hs0, show ratSq (0 : Rat) = 0 by unfold ratSq; grind] at hsq
      have h0 : βstar j = 0 := by
        have hle := rangeSum_le_single_t2 (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
          (f := fun k => ratSq (βstar k)) (fun _ _ _ => ratSq_nonneg _) hj0 hj1
        have hnn := ratSq_nonneg (βstar j)
        exact (ratSq_eq_zero_iff _).mp (by grind)
      have hlp := P.hlamPos j; have hln := P.hlamNeg j
      apply hzeroCase h0
      · dsimp only [wstar, tier2KktSplit]; rw [hk, ite_eq_left hgw, hs0]
        simp only [show ¬((0 : Rat) < 0) by grind, ↓reduceIte]
        unfold ratSoftAsym; split
        · grind
        · split <;> grind
      · dsimp only [wstar, tier2KktSplit]; rw [hk, ite_eq_left hgw, hs0]
        simp only [show ¬((0 : Rat) < 0) by grind, ↓reduceIte]
        unfold ratSoftAsym; split
        · grind
        · split <;> grind
    · have huniq : ∀ g' : Fin P.effNg, P.g0 g' ≤ j.val → j.val < P.g1 g' → g' = g := by
        intro g' h0' h1'
        obtain ⟨g0, _, _, hu⟩ := partition_unique_block_t2 P.effNg P.gPtr P.hgPtrMono j.val
          (by rw [P.hgPtr0]; exact Nat.zero_le _) (by rw [P.hgPtrLast]; exact j.isLt)
        exact (hu g' ⟨h0', h1'⟩).trans (hu g ⟨hj0, hj1⟩).symm
      have hblk_diff : ∃ A_blk Δ_blk : Rat, 0 ≤ A_blk ∧ 0 < Δ_blk ∧
          ∀ ε : Rat, ε.abs ≤ Δ_blk →
            loSat (P.lo j) (βstar j + ε) → hiSat (P.hi j) (βstar j + ε) →
            0 ≤ (1 / 2) * normSq (P.col j) * ratSq ε - vstar j * ε +
                (P.penCoord j (βstar j + ε) - P.penCoord j (βstar j)) +
                tier2KktSplit P βstar sStar g j * ε + A_blk * ratSq ε := by
        have hstep_base : ∀ (ε sNew : Rat),
            loSat (P.lo j) (βstar j + ε) → hiSat (P.hi j) (βstar j + ε) →
            0 ≤ sNew →
            rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (setCoord βstar j (βstar j + ε) k)) ≤
              ratSq sNew →
            0 ≤ (1 / 2) * normSq (P.col j) * ratSq ε - vstar j * ε +
                (P.blockPen g (setCoord βstar j (βstar j + ε)) sNew -
                  P.blockPen g βstar (sStar g)) := by
          intro ε sNew hloE hhiE hsNN hsSq
          let β' := setCoord βstar j (βstar j + ε)
          let s' : Fin P.effNg → Rat := fun g' => if g' = g then sNew else sStar g'
          have hβ' : P.BoxFeas β' := fun k => by
            unfold β' setCoord; by_cases hkj : k = j
            · subst hkj; simp [hloE, hhiE]
            · simp [hkj, hbox k]
          have hs' : P.NormBounds β' s' := fun g' => by
            dsimp only [s']; by_cases hgg : g' = g
            · subst hgg; simp only [↓reduceIte]; exact ⟨hsNN, hsSq⟩
            · simp only [hgg, ↓reduceIte]
              have heq : rangeSum (P.g0 g') (P.g1 g') (fun k => ratSq (β' k)) =
                  rangeSum (P.g0 g') (P.g1 g') (fun k => ratSq (βstar k)) :=
                rangeSum_congr fun k h0 h1 => by
                  have hne : k ≠ j := fun h => hgg (huniq g' (h ▸ h0) (h ▸ h1))
                  simp [β', setCoord, hne]
              rw [heq]; exact hnorm g'
          have hopt := hmin β' s' hβ' hs'
          have hfit := setCoord_fit_diff P βstar j (βstar j + ε)
          rw [show βstar j + ε - βstar j = ε by grind] at hfit
          have hpen : finSum (fun g' => P.blockPen g' β' (s' g')) -
              finSum (fun g' => P.blockPen g' βstar (sStar g')) =
              P.blockPen g β' sNew - P.blockPen g βstar (sStar g) := by
            rw [← finSum_sub]
            have hc : finSum (fun g' => P.blockPen g' β' (s' g') -
                  P.blockPen g' βstar (sStar g')) =
                finSum (fun g' => if g' = g then
                  P.blockPen g β' sNew - P.blockPen g βstar (sStar g) else 0) :=
              finSum_congr fun g' => by
                by_cases hgg : g' = g
                · subst hgg; simp [s']
                · simp only [hgg, ↓reduceIte]
                  have hβeq : ∀ k : Fin P.p, P.g0 g' ≤ k.val → k.val < P.g1 g' →
                      β' k = βstar k := fun k h0 h1 => by
                    have hne : k ≠ j := fun h => hgg (huniq g' (h ▸ h0) (h ▸ h1))
                    simp [β', setCoord, hne]
                  unfold UnifiedProb.blockPen
                  have hb : rangeSum (P.g0 g') (P.g1 g') (fun k => P.penCoord k (β' k)) =
                      rangeSum (P.g0 g') (P.g1 g') (fun k => P.penCoord k (βstar k)) :=
                    rangeSum_congr fun k h0 h1 => by rw [hβeq k h0 h1]
                  have ha : rangeSum (P.g0 g') (P.g1 g') (fun k => (β' k).abs) =
                      rangeSum (P.g0 g') (P.g1 g') (fun k => (βstar k).abs) :=
                    rangeSum_congr fun k h0 h1 => by rw [hβeq k h0 h1]
                  cases P.gKind g' <;> simp only [hb, ha, s', hgg, ↓reduceIte] <;> grind
            rw [hc, finSum_ite_eq]
          unfold UnifiedProb.unifiedObj at hopt; grind
        have hbase_pen_diff : ∀ ε : Rat,
            rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (setCoord βstar j (βstar j + ε) k)) -
            rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (βstar k)) =
            P.penCoord j (βstar j + ε) - P.penCoord j (βstar j) := fun ε => by
          rw [← rangeSum_sub_t2]; unfold rangeSum
          rw [finSum_congr (g := fun k => if k = j then
              P.penCoord j (βstar j + ε) - P.penCoord j (βstar j) else 0) (fun k => by
            by_cases hkj : k = j
            · subst hkj; simp [setCoord, hj0, hj1]
            · simp [setCoord, hkj]; intro _ _; grind), finSum_ite_eq]
        have hnorm_add : ∀ ε : Rat,
            rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (setCoord βstar j (βstar j + ε) k)) ≤
              ratSq (sStar g + ε.abs) := fun ε => by
          have hdiff : rangeSum (P.g0 g) (P.g1 g)
                (fun k => ratSq (setCoord βstar j (βstar j + ε) k)) -
              rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (βstar k)) =
              2 * βstar j * ε + ratSq ε := by
            rw [← rangeSum_sub_t2]; unfold rangeSum
            rw [finSum_congr (g := fun k => if k = j then 2 * βstar j * ε + ratSq ε else 0)
              (fun k => by
                by_cases hkj : k = j
                · subst hkj; simp [setCoord, hj0, hj1]; unfold ratSq; grind
                · simp [setCoord, hkj]; intro _ _; grind), finSum_ite_eq]
          have hsqb : ratSq (βstar j) ≤ ratSq (sStar g) :=
            Rat.le_trans (rangeSum_le_single_t2 (fun _ _ _ => ratSq_nonneg _) hj0 hj1)
              (hnorm g).2
          have habs : (βstar j).abs ≤ sStar g :=
            rat_le_of_sq_le_nn (rat_abs_nonneg _) (hnorm g).1
              (by rw [rat_abs_sq]; exact hsqb)
          have h2 : 2 * βstar j * ε ≤ 2 * sStar g * ε.abs := by
            have := rat_le_abs (βstar j * ε); rw [rat_abs_mul] at this
            have := Rat.mul_le_mul_of_nonneg_right habs (rat_abs_nonneg ε); grind
          have hns := (hnorm g).2
          have hsqE : ratSq (sStar g + ε.abs) =
              ratSq (sStar g) + 2 * sStar g * ε.abs + ratSq ε := by
            rw [← rat_abs_sq ε]; unfold ratSq; grind
          grind
        cases hk : P.gKind g with
        | bwen =>
          refine ⟨0, 1, Rat.le_refl, by decide, fun ε _ hloE hhiE => ?_⟩
          have h := hstep_base ε (sStar g + ε.abs) hloE hhiE
            (Rat.add_nonneg (hnorm g).1 (rat_abs_nonneg ε)) (hnorm_add ε)
          unfold UnifiedProb.blockPen at h; rw [hk] at h
          dsimp only [tier2KktSplit]; rw [hk]
          have hd := hbase_pen_diff ε; grind
        | elitist =>
          by_cases hgw : 0 < P.gWeight g
          · have hne0 : βstar j ≠ 0 := fun h0 => hEZ ⟨hk, hgw, h0⟩
            have hΔ : 0 < (βstar j).abs := by
              rw [rat_abs_eq]; split <;> grind
            refine ⟨P.gWeight g / 2, (βstar j).abs,
              rat_div_nonneg (P.hgWeight g) (by decide), hΔ, fun ε hε hloE hhiE => ?_⟩
            have h := hstep_base ε (sStar g + ε.abs) hloE hhiE
              (Rat.add_nonneg (hnorm g).1 (rat_abs_nonneg ε)) (hnorm_add ε)
            unfold UnifiedProb.blockPen at h; rw [hk] at h; dsimp only at h
            have hd := hbase_pen_diff ε
            let l1 := rangeSum (P.g0 g) (P.g1 g) (fun k => (βstar k).abs)
            have hl1_diff : rangeSum (P.g0 g) (P.g1 g)
                  (fun k => (setCoord βstar j (βstar j + ε) k).abs) - l1 =
                (βstar j + ε).abs - (βstar j).abs := by
              dsimp only [l1]; rw [← rangeSum_sub_t2]; unfold rangeSum
              rw [finSum_congr (g := fun k => if k = j then
                  (βstar j + ε).abs - (βstar j).abs else 0) (fun k => by
                by_cases hkj : k = j
                · subst hkj; simp [setCoord, hj0, hj1]
                · simp [setCoord, hkj]; intro _ _; grind), finSum_ite_eq]
            dsimp only [tier2KktSplit]; rw [hk, ite_eq_left hgw]
            by_cases hpos : 0 < βstar j
            · simp only [hpos, ↓reduceIte]
              have habs_eq : (βstar j + ε).abs - (βstar j).abs = ε := by
                have h1 : (βstar j).abs = βstar j := by rw [rat_abs_eq]; simp [Rat.le_of_lt hpos]
                have h2 : 0 ≤ βstar j + ε := by rw [h1] at hε; have := rat_neg_le_abs ε; grind
                rw [h1, rat_abs_eq (βstar j + ε), ite_eq_left h2]; grind
              have hsqE : ratSq (l1 + ε) - ratSq l1 = 2 * l1 * ε + ratSq ε := by unfold ratSq; grind
              have hE : rangeSum (P.g0 g) (P.g1 g)
                    (fun k => (setCoord βstar j (βstar j + ε) k).abs) = l1 + ε := by grind
              rw [hE] at h; grind
            · have hneg : βstar j < 0 := by grind
              simp only [hpos, hneg, ↓reduceIte]
              have habs_eq : (βstar j + ε).abs - (βstar j).abs = -ε := by
                have h1 : (βstar j).abs = -βstar j := by
                  rw [rat_abs_eq]; simp [show ¬(0 ≤ βstar j) by grind]
                have h2 : βstar j + ε ≤ 0 := by rw [h1] at hε; have := rat_le_abs ε; grind
                by_cases hz : 0 ≤ βstar j + ε
                · have : βstar j + ε = 0 := by grind
                  rw [this, show (0 : Rat).abs = 0 by decide, h1]; grind
                · rw [h1, rat_abs_eq (βstar j + ε)]; simp [hz]; grind
              have hsqE : ratSq (l1 - ε) - ratSq l1 = -2 * l1 * ε + ratSq ε := by
                unfold ratSq; grind
              have hE : rangeSum (P.g0 g) (P.g1 g)
                    (fun k => (setCoord βstar j (βstar j + ε) k).abs) = l1 - ε := by grind
              rw [hE] at h; grind
          · have hgw0 : P.gWeight g = 0 := by have := P.hgWeight g; grind
            refine ⟨0, 1, Rat.le_refl, by decide, fun ε _ hloE hhiE => ?_⟩
            have h := hstep_base ε (sStar g + ε.abs) hloE hhiE
              (Rat.add_nonneg (hnorm g).1 (rat_abs_nonneg ε)) (hnorm_add ε)
            unfold UnifiedProb.blockPen at h; rw [hk, hgw0] at h
            dsimp only [tier2KktSplit]; rw [hk, ite_eq_right hgw]
            have hd := hbase_pen_diff ε; grind
        | groupSgl =>
          by_cases hgw : 0 < P.gWeight g
          · have hsne0 : sStar g ≠ 0 := fun h0 => hSZ ⟨hk, hgw, h0⟩
            have hsPos : 0 < sStar g := by have := (hnorm g).1; grind
            have hsqEq := ((hgrp g).2 hk hgw).1
            refine ⟨P.gWeight g / (2 * sStar g), sStar g,
              rat_div_nonneg (P.hgWeight g) (by grind), hsPos, fun ε hε hloE hhiE => ?_⟩
            let sNew : Rat := sStar g + (βstar j / sStar g) * ε + (1 / (2 * sStar g)) * ratSq ε
            have hβ_le_s : (βstar j).abs ≤ sStar g :=
              rat_le_of_sq_le_nn (rat_abs_nonneg _) (Rat.le_of_lt hsPos)
                (by rw [rat_abs_sq, ← hsqEq]
                    exact rangeSum_le_single_t2 (fun _ _ _ => ratSq_nonneg _) hj0 hj1)
            have hsNew_nn : 0 ≤ sNew := by
              have h1 : ((βstar j / sStar g) * ε).abs ≤ sStar g := by
                rw [rat_abs_mul, rat_abs_div_pos_t2 hsPos]
                have hdiv : (βstar j).abs / sStar g ≤ 1 :=
                  (rat_div_le_iff hsPos).mpr (by grind)
                have hm := Rat.mul_le_mul_of_nonneg_right hdiv (rat_abs_nonneg ε); grind
              have h2 : 0 ≤ (1 / (2 * sStar g)) * ratSq ε :=
                Rat.mul_nonneg (rat_div_nonneg (by decide) (by grind)) (ratSq_nonneg ε)
              have := rat_neg_le_abs ((βstar j / sStar g) * ε); dsimp only [sNew]; grind
            have hsNew_sq : rangeSum (P.g0 g) (P.g1 g)
                  (fun k => ratSq (setCoord βstar j (βstar j + ε) k)) ≤ ratSq sNew := by
              have hdiff : rangeSum (P.g0 g) (P.g1 g)
                    (fun k => ratSq (setCoord βstar j (βstar j + ε) k)) -
                  rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (βstar k)) =
                  2 * βstar j * ε + ratSq ε := by
                rw [← rangeSum_sub_t2]; unfold rangeSum
                rw [finSum_congr (g := fun k => if k = j then 2 * βstar j * ε + ratSq ε else 0)
                  (fun k => by
                    by_cases hkj : k = j
                    · subst hkj; simp [setCoord, hj0, hj1]; unfold ratSq; grind
                    · simp [setCoord, hkj]; intro _ _; grind), finSum_ite_eq]
              have hexp : ratSq sNew = ratSq (sStar g) + 2 * βstar j * ε + ratSq ε +
                  ratSq ((βstar j / sStar g) * ε + (1 / (2 * sStar g)) * ratSq ε) := by
                dsimp only [sNew]; unfold ratSq; grind
              have hnn := ratSq_nonneg ((βstar j / sStar g) * ε + (1 / (2 * sStar g)) * ratSq ε)
              grind
            have h := hstep_base ε sNew hloE hhiE hsNew_nn hsNew_sq
            unfold UnifiedProb.blockPen at h; rw [hk] at h; dsimp only at h
            have hd := hbase_pen_diff ε
            dsimp only [tier2KktSplit]; rw [hk, ite_eq_left hgw, ite_eq_left hsPos]
            have hmul1 : P.gWeight g * (sNew - sStar g) =
                (P.gWeight g / sStar g) * βstar j * ε +
                (P.gWeight g / (2 * sStar g)) * ratSq ε := by
              dsimp only [sNew]; grind
            grind
          · have hgw0 : P.gWeight g = 0 := by have := P.hgWeight g; grind
            refine ⟨0, 1, Rat.le_refl, by decide, fun ε _ hloE hhiE => ?_⟩
            have h := hstep_base ε (sStar g + ε.abs) hloE hhiE
              (Rat.add_nonneg (hnorm g).1 (rat_abs_nonneg ε)) (hnorm_add ε)
            unfold UnifiedProb.blockPen at h; rw [hk, hgw0] at h
            dsimp only [tier2KktSplit]; rw [hk, ite_eq_right hgw]
            have hd := hbase_pen_diff ε; grind
      obtain ⟨A_blk, Δ_blk, hAblk, hΔblk, hquad⟩ := hblk_diff
      have hA_nn : 0 ≤ (1 / 2) * normSq (P.col j) + P.rho j / 2 + A_blk := by
        have h1 := normSq_nonneg (P.col j); have h2 := P.hrho j; grind
      apply coord_pen_sub_of_lin_bounds P j (hρPos j) (hbox j).1 (hbox j).2
      · intro z hgt hhiz
        let Δ : Rat := min Δ_blk (if βstar j < 0 then min (z - βstar j) (-βstar j) else z - βstar j)
        have hΔpos : 0 < Δ := by
          dsimp only [Δ]; refine rat_lt_min_t2 hΔblk ?_
          split
          · exact rat_lt_min_t2 (by grind) (by grind)
          · grind
        apply rat_quad_nonneg_implies_lin_nonneg hA_nn hΔpos
        intro ε hε0 hεle
        have hεblk : ε.abs ≤ Δ_blk := by
          rw [rat_abs_eq ε, ite_eq_left (Rat.le_of_lt hε0)]
          exact Rat.le_trans hεle (rat_min_le_left_t2 _ _)
        have hεz : ε ≤ z - βstar j := by
          have h1 := Rat.le_trans hεle (rat_min_le_right_t2 _ _)
          split at h1
          · exact Rat.le_trans h1 (rat_min_le_left_t2 _ _)
          · exact h1
        have hloE : loSat (P.lo j) (βstar j + ε) := by
          have h := (hbox j).1; cases hL : P.lo j <;> rw [hL] at h
          · trivial
          · dsimp only [loSat] at h ⊢; grind
        have hhiE : hiSat (P.hi j) (βstar j + ε) := by
          cases hH : P.hi j <;> rw [hH] at hhiz
          · trivial
          · dsimp only [hiSat] at hhiz ⊢; grind
        have hq := hquad ε hεblk hloE hhiE
        by_cases hge0 : 0 ≤ βstar j
        · simp only [hge0, ↓reduceIte]
          rw [(penCoord_step_up_rat P j hε0).1 hge0] at hq; dsimp only [wstar]; grind
        · have hneg : βstar j < 0 := by grind
          simp only [hge0, ↓reduceIte]
          have hεneg : ε ≤ -βstar j := by
            have h1 := Rat.le_trans hεle (rat_min_le_right_t2 _ _)
            simp only [hneg, ↓reduceIte] at h1
            exact Rat.le_trans h1 (rat_min_le_right_t2 _ _)
          rw [(penCoord_step_up_rat P j hε0).2 hneg hεneg] at hq; dsimp only [wstar]; grind
      · intro z hlt hloz
        let Δ : Rat := min Δ_blk (if 0 < βstar j then min (βstar j - z) (βstar j) else βstar j - z)
        have hΔpos : 0 < Δ := by
          dsimp only [Δ]; refine rat_lt_min_t2 hΔblk ?_
          split
          · exact rat_lt_min_t2 (by grind) (by grind)
          · grind
        apply rat_quad_nonneg_implies_lin_nonneg hA_nn hΔpos
        intro ε hε0 hεle
        have hεblk : (-ε).abs ≤ Δ_blk := by
          rw [rat_abs_neg, rat_abs_eq ε, ite_eq_left (Rat.le_of_lt hε0)]
          exact Rat.le_trans hεle (rat_min_le_left_t2 _ _)
        have hεz : ε ≤ βstar j - z := by
          have h1 := Rat.le_trans hεle (rat_min_le_right_t2 _ _)
          split at h1
          · exact Rat.le_trans h1 (rat_min_le_left_t2 _ _)
          · exact h1
        have hloE : loSat (P.lo j) (βstar j + (-ε)) := by
          cases hL : P.lo j <;> rw [hL] at hloz
          · trivial
          · dsimp only [loSat] at hloz ⊢; grind
        have hhiE : hiSat (P.hi j) (βstar j + (-ε)) := by
          have h := (hbox j).2; cases hH : P.hi j <;> rw [hH] at h
          · trivial
          · dsimp only [hiSat] at h ⊢; grind
        have hq := hquad (-ε) hεblk hloE hhiE
        rw [show βstar j + -ε = βstar j - ε by grind,
          show ratSq (-ε) = ratSq ε by unfold ratSq; grind] at hq
        by_cases hle0 : βstar j ≤ 0
        · simp only [hle0, ↓reduceIte]
          rw [(penCoord_step_dn_rat P j hε0).2 hle0] at hq; dsimp only [wstar]; grind
        · have hpos : 0 < βstar j := by grind
          simp only [hle0, ↓reduceIte]
          have hεpos : ε ≤ βstar j := by
            have h1 := Rat.le_trans hεle (rat_min_le_right_t2 _ _)
            simp only [hpos, ↓reduceIte] at h1
            exact Rat.le_trans h1 (rat_min_le_right_t2 _ _)
          rw [(penCoord_step_dn_rat P j hε0).1 hpos hεpos] at hq; dsimp only [wstar]; grind

/-- **Exact Tier-2 Block Strong Duality Sum Identity (`<= std3`):**
Combines `tier2_kkt_stationarity` + `optConjCoord_quad_perturb` + the 3 exact first-order
cancellations (`tier2_fit_cancellation`, `tier2_elitist_cancellation`,
`tier2_sgl_active_cancellation`) into a single linear-in-`ε` infimal-convolution dual gap bound! -/
public theorem tier2_infconv_dual_gap_le (P : UnifiedProb)
    (hρPos : ∀ j : Fin P.p, 0 < P.rho j)
    {ρMin : Rat} (hρMin : 0 < ρMin) (hρLo : ∀ j : Fin P.p, ρMin ≤ P.rho j)
    {β βstar : RVec P.p} {s sStar : Fin P.effNg → Rat} {δ_sc ε : Rat}
    (hsc : Tier2StrictComp P βstar sStar δ_sc)
    (_hβ : P.BoxFeas β) (_hs : P.NormBounds β s)
    (hobj : P.unifiedObj β s - P.unifiedObj βstar sStar ≤ ε)
    {θ : RVec P.n} {u : RVec P.p} {uMax : Fin P.effNg → Rat}
    (hUbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0 →
      ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → u j = 0) :
    let θstar := P.res βstar
    let D_ic : Rat :=
      dot P.y θ - (1 / 2) * normSq θ -
        finSum (fun g : Fin P.effNg =>
          tier2BlockH1 P g (uMax g) +
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.optConjCoord j (P.xtVec θ j - u j)))
    P.unifiedObj β s - D_ic ≤
      ε + (1 / 2) * normSq (vecSub θ θstar) +
      finSum (fun g : Fin P.effNg =>
        (match P.gKind g with
         | .bwen => 0
         | .elitist =>
           if 0 < P.gWeight g then
             let l1Star := rangeSum (P.g0 g) (P.g1 g) (fun j => (βstar j).abs)
             (P.gWeight g / 2) * ratSq l1Star + ratSq (uMax g) / (2 * P.gWeight g) -
               rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j)
           else 0
         | .groupSgl =>
           if 0 < P.gWeight g then
             P.gWeight g * sStar g - rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j)
           else 0) +
        rangeSum (P.g0 g) (P.g1 g) (fun j =>
          ratSq ((P.xtVec θ j - u j) - (P.xtVec θstar j - tier2KktSplit P βstar sStar g j)) /
            (2 * ρMin))) := by
  intro θstar D_ic
  have hfit := tier2_fit_cancellation P βstar θ
  have hblk_le : ∀ g : Fin P.effNg,
      P.blockPen g βstar (sStar g) + tier2BlockH1 P g (uMax g) +
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.optConjCoord j (P.xtVec θ j - u j)) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => βstar j * P.xtVec θ j) ≤
      (match P.gKind g with
       | .bwen => 0
       | .elitist =>
         if 0 < P.gWeight g then
           let l1Star := rangeSum (P.g0 g) (P.g1 g) (fun j => (βstar j).abs)
           (P.gWeight g / 2) * ratSq l1Star + ratSq (uMax g) / (2 * P.gWeight g) -
             rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j)
         else 0
       | .groupSgl =>
         if 0 < P.gWeight g then
           P.gWeight g * sStar g - rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j)
         else 0) +
      rangeSum (P.g0 g) (P.g1 g) (fun j =>
        ratSq ((P.xtVec θ j - u j) - (P.xtVec θstar j - tier2KktSplit P βstar sStar g j)) /
          (2 * ρMin)) := by
    intro g
    have hcoord : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
        P.penCoord j (βstar j) + P.optConjCoord j (P.xtVec θ j - u j) -
          βstar j * P.xtVec θ j ≤
        -u j * βstar j +
          ratSq ((P.xtVec θ j - u j) - (P.xtVec θstar j - tier2KktSplit P βstar sStar g j)) /
            (2 * ρMin) := by
      intro j hj0 hj1
      have hkkt := tier2_kkt_stationarity P hρPos hsc g j hj0 hj1
      have hp := P.optConjCoord_quad_perturb j (hρPos j) (w := P.xtVec θ j - u j) hkkt
      have hdiv_le : ratSq ((P.xtVec θ j - u j) -
            (P.xtVec θstar j - tier2KktSplit P βstar sStar g j)) / (2 * P.rho j) ≤
          ratSq ((P.xtVec θ j - u j) -
            (P.xtVec θstar j - tier2KktSplit P βstar sStar g j)) / (2 * ρMin) := by
        have hsq := ratSq_nonneg ((P.xtVec θ j - u j) -
          (P.xtVec θstar j - tier2KktSplit P βstar sStar g j))
        have h1 : 0 < 2 * ρMin := by grind
        have h2 : 2 * ρMin ≤ 2 * P.rho j := by have := hρLo j; grind
        rw [rat_div_le_iff (by grind : 0 < 2 * P.rho j)]
        have hm := Rat.mul_le_mul_of_nonneg_left h2 (rat_div_nonneg hsq h1)
        rw [rat_div_mul_cancel_t2 (by grind)] at hm; exact hm
      grind
    have hnegSum : -rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j) =
        rangeSum (P.g0 g) (P.g1 g) (fun j => -u j * βstar j) := by
      have h1 := rangeSum_mul_left_t2 (P.g0 g) (P.g1 g) (-1 : Rat) (fun j => u j * βstar j)
      have h2 : rangeSum (P.g0 g) (P.g1 g) (fun j => (-1 : Rat) * (u j * βstar j)) =
          rangeSum (P.g0 g) (P.g1 g) (fun j => -u j * βstar j) :=
        rangeSum_congr fun _ _ _ => by grind
      rw [h2] at h1; grind
    have hsum : rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (βstar j)) +
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.optConjCoord j (P.xtVec θ j - u j)) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => βstar j * P.xtVec θ j) ≤
        -rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j) +
        rangeSum (P.g0 g) (P.g1 g) (fun j =>
          ratSq ((P.xtVec θ j - u j) - (P.xtVec θstar j - tier2KktSplit P βstar sStar g j)) /
            (2 * ρMin)) := by
      rw [← rangeSum_add, ← rangeSum_sub_t2, hnegSum, ← rangeSum_add]
      exact rangeSum_le hcoord
    have huZeroSum : (P.gKind g = .bwen ∨ P.gWeight g = 0) →
        rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j) = 0 := fun hcond => by
      rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun j h0 h1 => by
        rw [hUbwen g hcond j h0 h1]; grind)]
      unfold rangeSum; rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl),
        finSum_zero]
    unfold UnifiedProb.blockPen tier2BlockH1
    cases hk : P.gKind g with
    | bwen =>
      have h0 := huZeroSum (Or.inl hk); dsimp only; rw [h0] at hsum; grind
    | elitist =>
      dsimp only
      by_cases hgw : 0 < P.gWeight g
      · simp only [hgw, ↓reduceIte]; grind
      · have hgw0 : P.gWeight g = 0 := by have := P.hgWeight g; grind
        have h0 := huZeroSum (Or.inr hgw0)
        rw [ite_eq_right hgw, hgw0] at *; rw [h0] at hsum; grind
    | groupSgl =>
      dsimp only
      by_cases hgw : 0 < P.gWeight g
      · simp only [hgw, ↓reduceIte]; grind
      · have hgw0 : P.gWeight g = 0 := by have := P.hgWeight g; grind
        have h0 := huZeroSum (Or.inr hgw0)
        rw [ite_eq_right hgw, hgw0] at *; rw [h0] at hsum; grind
  have hpart : finSum (fun g : Fin P.effNg =>
        rangeSum (P.g0 g) (P.g1 g) (fun j => βstar j * P.xtVec θ j)) =
      finSum (fun j : Fin P.p => βstar j * P.xtVec θ j) :=
    finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono _
  have hsum_blk := finSum_le hblk_le
  rw [finSum_sub, finSum_add, finSum_add, hpart] at hsum_blk
  dsimp only [D_ic]
  unfold UnifiedProb.unifiedObj at hobj ⊢
  rw [finSum_add]
  grind

end

end LeanQbe.T.Examples.NumOpt.Spec
