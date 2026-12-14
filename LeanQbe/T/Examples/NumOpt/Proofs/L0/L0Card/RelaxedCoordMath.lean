/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualHalfCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.RelaxedCoordMath`: Shared Support-`K` Drift, Dual, & RN-Even Step Math

Pure (`<= std3`, zero `sorry`, zero legacy tactics, zero C0 stepping) support-`K` building blocks
shared by BOTH `RelaxedPolyKMath.lean` (`ρ > 0` polynomial + support-`K`) AND `RelaxedRscMath.lean`
(`ρ = 0` Pure BSS under `RestrictedStrongConvex P K μK`):
1. `l0CardDriftK`, `l0CardEpsCoordK` (parameterized by `cMin ≥ 2^-200`), `l0CardDualFpErrK`
   (matching `bwenCoordConjHiPGenCompSpec`, ZERO `p`, works at `ρ = 0`!).
2. `l0_card_k_coord_curv_g_prox` & `l0_card_k_res_add_step` (RN-even active coordinate update &
   residual update for BOTH `cMin = Rg.ρMin` and `cMin = μK` at `ρ = 0`!).
3. Shared `card_penCoord_diff_le`, `leaf_res_abs_le_MrK`, `leaf_obj_sub_of_supported`, and
   nonnegativity helpers for `l0LeafPrimalFpErrK`, `l0CardDualFpErrK`, `l0CardNudgeErr`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath

open LeanQbe.T LeanQbe.T.FC FC.Head Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath

@[expose] public section

/-! ## 1. Support-`K` Drift, Coord Rounding, & Outward Dual-Lower Definitions -/

/-- Support-`K` in-sweep residual drift after `t` active (`FIXED1`) updates following a per-sweep
sparse column-major refresh (`l0LeafDeltaR0K`). -/
def l0CardDriftK (K t : Nat) (M_y M_X M_β : Rat) : Rat :=
  ratPow (1 + u64) t *
    (l0LeafDeltaR0K K M_y M_X M_β + (t : Rat) * (8 * u64 * l0LeafMrK K M_y M_X M_β + 2 * eta64))

/-- Support-`K` per-coordinate RN-even rounding error parameterized by `cMin` (`ρMin` for `ρ > 0`,
`μK` for `ρ = 0` Pure BSS RSC). Matches `l0LeafECycK`'s `ec` identically when `cMin = ρMin`. -/
def l0CardEpsCoordK (n K : Nat) (M_X M_y M_β _M_lam M_ρ cMin : Rat) : Rat :=
  let MrK := l0LeafMrK K M_y M_X M_β
  let cMax := l0LeafCMax n M_X M_ρ
  let mg := (n : Rat) * ratSq M_X * M_β + (n : Rat) * M_X * MrK
  let dCol := 2 * (n : Rat) * (n : Rat) * u64 * ratSq M_X + 2 * (n : Rat) * eta64
  let dA := (1 + u64) * dCol + u64 * cMax
  let dDiag := (1 + u64) * dCol * M_β + u64 * (n : Rat) * ratSq M_X * M_β + eta64
  let dDot := 2 * (n : Rat) * (n : Rat) * u64 * M_X * l0LeafMrHatK K M_y M_X M_β +
    2 * (n : Rat) * eta64
  let dC := (1 + u64) * (dDot + (n : Rat) * M_X * l0LeafDeltaRMaxK K M_y M_X M_β + dDiag) + u64 * mg
  ((2 + u64) * u64 * (mg + dC) + dC) / (cMin / 2) + (mg * dA) / ((cMin / 2) * cMin) + eta64

/-- Support-`K` correlation bound `M_v = n * M_X * MrHatK` for `bwenCoordConjHiPGenCompSpec`. -/
def l0CardDualMvK (n K : Nat) (M_X M_y M_β : Rat) : Rat :=
  (n : Rat) * M_X * l0LeafMrHatK K M_y M_X M_β

/-- Support-`K` `iv_dot_f64` correlation half-width `δ_v` (ZERO `p`!). -/
def l0CardDualDvK (n K : Nat) (M_X M_y M_β : Rat) : Rat :=
  32 * (n : Rat) * u64 * l0CardDualMvK n K M_X M_y M_β + 32 * (n : Rat) * eta64

/-- Support-`K` per-coordinate conjugate rounding overhead from `bwenCoordConjHiPGenCompSpec`
(ZERO `p`, works at BOTH `ρ > 0` AND `ρ = 0` Pure BSS!). -/
def l0CardDualConjDeltaK (n K : Nat) (M_X M_y M_β M_lam M_ρ : Rat) : Rat :=
  coordConjDeltaGen M_β M_lam M_ρ (l0CardDualMvK n K M_X M_y M_β) (l0CardDualDvK n K M_X M_y M_β)

/-- Support-`K` total outward dual-lower error (`bwen_l0_card_compute_conj` +
`bwen_l0_card_node_dual_lower` at `u = 0, k1 ≤ K`, ZERO `p`, works at `ρ = 0` Pure BSS!). -/
def l0CardDualFpErrK (n K : Nat) (M_X M_y M_β M_lam M_ρ M_lam0 : Rat) : Rat :=
  let M_rh := l0LeafMrHatK K M_y M_X M_β
  let M_df := (n : Rat) * (M_y * M_rh + ratSq M_rh)
  let M_v := l0CardDualMvK n K M_X M_y M_β
  let δ_c := l0CardDualConjDeltaK n K M_X M_y M_β M_lam M_ρ
  let M_cj := (K : Rat) * (M_β * (M_v + M_lam) + M_ρ * ratSq M_β)
  let M_l0 := (K : Rat) * M_lam0
  let E_df := 128 * ((n : Rat) + 1) * u64 * M_df + 128 * ((n : Rat) + 1) * eta64
  let E_l0 := (K : Rat) * (8 * u64 * M_l0 + 8 * eta64)
  let E_cj := 2 * (K : Rat) * δ_c + 64 * ((K : Rat) + 1) * u64 * M_cj + 64 * ((K : Rat) + 1) * eta64
  let M_base := M_df + E_df + M_l0 + E_l0
  E_df + E_l0 + E_cj + 4 * u64 * M_base + 4 * eta64 + 4 * u64 * (M_base + M_cj + E_cj) + 4 * eta64

end

public section

/-! ## 2. Basic Envelopes, Nonnegativity, & Penalty Lipschitz Lemmas -/

private theorem ratSoftAsym_abs_le_k {lp ln x : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    (ratSoftAsym lp ln x).abs ≤ x.abs := by
  unfold ratSoftAsym; rw [rat_abs_eq x]
  by_cases h1 : lp < x
  · simp only [h1, ↓reduceIte, show (0 : Rat) ≤ x by grind]
    rw [rat_abs_eq (x - lp), ite_eq_left (by grind)]; grind
  · by_cases h2 : x < -ln
    · simp only [h1, h2, ↓reduceIte, show ¬((0 : Rat) ≤ x) by grind]
      rw [rat_abs_eq (x + ln), ite_eq_right (by grind : ¬(0 ≤ x + ln))]; grind
    · simp only [h1, h2, ↓reduceIte, show (0 : Rat).abs = 0 by decide]; split <;> grind

private theorem ratPow_ge_one_k (t : Nat) : (1 : Rat) ≤ ratPow (1 + u64) t := by
  induction t with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [ratPow_succ]
    have h1 := Rat.mul_le_mul_of_nonneg_right (by have := u64_pos; grind : (1 : Rat) ≤ 1 + u64)
      (by grind : (0 : Rat) ≤ ratPow (1 + u64) k)
    grind

private theorem ratPow_mono_k {a b : Nat} (h : a ≤ b) :
    ratPow (1 + u64) a ≤ ratPow (1 + u64) b := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    rw [ratPow_succ]
    have h1 := Rat.mul_le_mul_of_nonneg_right (by have := u64_pos; grind : (1 : Rat) ≤ 1 + u64)
      (by have := ratPow_ge_one_k m; grind : (0 : Rat) ≤ ratPow (1 + u64) m)
    grind

theorem l0LeafMrK_nonneg (K : Nat) {M_y M_X M_β : Rat}
    (hMy : 0 ≤ M_y) (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β) : 0 ≤ l0LeafMrK K M_y M_X M_β := by
  unfold l0LeafMrK
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hMX) hMβ; grind

theorem l0LeafMrK_le_Mr {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hKp : K ≤ p) : l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β ≤ Rg.M_r := by
  unfold l0LeafMrK BwenBoxRegime.M_r
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hKp)
    (Rat.mul_nonneg Rg.hMX Rg.hMβ)
  grind

theorem l0LeafDeltaR0K_nonneg (K : Nat) {M_y M_X M_β : Rat}
    (hMy : 0 ≤ M_y) (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β) : 0 ≤ l0LeafDeltaR0K K M_y M_X M_β := by
  unfold l0LeafDeltaR0K
  have hmr := l0LeafMrK_nonneg K hMy hMX hMβ
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
    (Rat.natCast_nonneg (a := K))) hmr
  have h2 :=
    Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
  grind

theorem l0LeafDeltaRMaxK_nonneg (K : Nat) {M_y M_X M_β : Rat}
    (hMy : 0 ≤ M_y) (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β) : 0 ≤ l0LeafDeltaRMaxK K M_y M_X M_β := by
  unfold l0LeafDeltaRMaxK
  have hmr := l0LeafMrK_nonneg K hMy hMX hMβ
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 24 * u64)
    (Rat.natCast_nonneg (a := K))) hmr
  have h2 :=
    Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by have := eta64_pos; grind : 0 ≤ 12 * eta64)
  grind

theorem l0LeafMrHatK_nonneg (K : Nat) {M_y M_X M_β : Rat}
    (hMy : 0 ≤ M_y) (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β) : 0 ≤ l0LeafMrHatK K M_y M_X M_β := by
  unfold l0LeafMrHatK
  have := l0LeafMrK_nonneg K hMy hMX hMβ; have := l0LeafDeltaRMaxK_nonneg K hMy hMX hMβ; grind

theorem l0LeafDeltaRMaxK_le_card {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hKp : K ≤ p) : l0LeafDeltaRMaxK K Rg.M_y Rg.M_X Rg.M_β ≤ l0CardDeltaRMax Rg := by
  unfold l0LeafDeltaRMaxK l0CardDeltaRMax
  have hmr := l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ
  have hmrLe := l0LeafMrK_le_Mr Rg hKp
  have hKpR : (K : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hKp
  have h1 := rat_mul_le_mul (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 24 * u64)
      (Rat.natCast_nonneg (a := K))) hmr
    (by have := Rat.mul_le_mul_of_nonneg_left hKpR (by have := u64_pos; grind : 0 ≤ 24 * u64)
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos); grind :
      24 * u64 * (K : Rat) ≤ 65536 * (p : Rat) * u64) hmrLe
  have h2 := Rat.mul_le_mul_of_nonneg_right hKpR (Rat.le_of_lt eta64_pos)
  have hpE := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
  grind

theorem l0LeafMrHatK_le_card {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hKp : K ≤ p) : l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β ≤ l0CardMrHat Rg := by
  unfold l0LeafMrHatK l0CardMrHat
  have := l0LeafMrK_le_Mr Rg hKp; have := l0LeafDeltaRMaxK_le_card Rg hKp; grind

theorem l0CardDriftK_zero (K : Nat) (M_y M_X M_β : Rat) :
    l0CardDriftK K 0 M_y M_X M_β = l0LeafDeltaR0K K M_y M_X M_β := by
  unfold l0CardDriftK; rw [ratPow_zero]; grind

theorem l0CardDriftK_mono {K a b : Nat} {M_y M_X M_β : Rat}
    (hMy : 0 ≤ M_y) (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β) (hab : a ≤ b) :
    l0CardDriftK K a M_y M_X M_β ≤ l0CardDriftK K b M_y M_X M_β := by
  unfold l0CardDriftK
  have hmr := l0LeafMrK_nonneg K hMy hMX hMβ
  have hstepNN : 0 ≤ 8 * u64 * l0LeafMrK K M_y M_X M_β + 2 * eta64 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) hmr; have := eta64_pos; grind
  have h0NN := l0LeafDeltaR0K_nonneg K hMy hMX hMβ
  have habR := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hab) hstepNN
  exact rat_mul_le_mul (by have := ratPow_ge_one_k a; grind)
    (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := a)) hstepNN; grind)
    (ratPow_mono_k hab) (by grind)

theorem l0CardDriftK_le_max {K t : Nat} {M_y M_X M_β : Rat}
    (hMy : 0 ≤ M_y) (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β)
    (hKM : K ≤ l0CardMaxP) (ht : t ≤ K) :
    l0CardDriftK K t M_y M_X M_β ≤ l0LeafDeltaRMaxK K M_y M_X M_β := by
  unfold l0CardDriftK l0LeafDeltaRMaxK
  have hmr := l0LeafMrK_nonneg K hMy hMX hMβ
  have hpow2 : ratPow (1 + u64) t ≤ 2 :=
    ratPow_one_add_u64_le_two (by unfold l0CardMaxP at hKM; omega)
  have hstepNN : 0 ≤ 8 * u64 * l0LeafMrK K M_y M_X M_β + 2 * eta64 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) hmr; have := eta64_pos; grind
  have htK := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ht) hstepNN
  have h0NN := l0LeafDeltaR0K_nonneg K hMy hMX hMβ
  have hsumNN : 0 ≤ l0LeafDeltaR0K K M_y M_X M_β + (t : Rat) * (8 * u64 * l0LeafMrK K M_y M_X M_β
    + 2 * eta64) := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := t)) hstepNN; grind
  have hsumLe : l0LeafDeltaR0K K M_y M_X M_β + (t : Rat) * (8 * u64 * l0LeafMrK K M_y M_X M_β + 2
    * eta64) ≤
      12 * (K : Rat) * u64 * l0LeafMrK K M_y M_X M_β + 6 * (K : Rat) * eta64 := by
    unfold l0LeafDeltaR0K; grind
  have hmul := rat_mul_le_mul (by have := ratPow_ge_one_k t; grind) hsumNN hpow2 hsumLe
  grind

/-- Exact support-`K` residual bound `|B.res β i| ≤ l0LeafMrK K` when `supportCount β ≤ K`. -/
theorem leaf_res_abs_le_MrK {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) (hSupp : supportCount β ≤ K) (i : Fin n) :
    (B.res β i).abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β := by
  unfold BwenProblem.res vecSub BwenProblem.matVec
  have htri := rat_abs_add_le (B.y i) (-(finSum fun j => B.X i j * β j))
  rw [show B.y i + -(finSum fun j => B.X i j * β j) = B.y i - finSum (fun j => B.X i j * β j)
    by grind, rat_abs_neg] at htri
  have hl1 : (finSum fun j => B.X i j * β j).abs ≤
      finSum (fun j : Fin p => if decide (β j ≠ 0) then Rg.M_X * Rg.M_β else 0) := by
    refine Rat.le_trans (finSum_abs_le_l1 _) ?_
    unfold l1Norm; refine finSum_le fun j => ?_
    dsimp only
    by_cases hz : β j = 0
    · have hdec : decide (β j ≠ 0) = false := decide_eq_false (fun hne => hne hz)
      rw [hdec, hz]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show B.X i j * 0 = 0 by grind, show (0 : Rat).abs = 0 by decide]; exact Rat.le_refl
    · simp only [hz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i j) (Rg.boxFeas_abs_le hβ
        j)
  rw [finSum_ite_bool_const] at hl1
  have hsc : finCount (fun j : Fin p => decide (β j ≠ 0)) = supportCount β :=
    finCount_congr fun j => by by_cases hz : β j = 0 <;> simp [hz]
  rw [hsc] at hl1
  have hK := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hSupp)
    (Rat.mul_nonneg Rg.hMX Rg.hMβ)
  have hyi := Rg.hy i; unfold l0LeafMrK; grind

/-- Local Lipschitz + quadratic upper bound on `B.penCoord j u - B.penCoord j v`. -/
theorem card_penCoord_diff_le {n p : Nat} (B : BwenProblem n p) (R : BwenBoxRegime B)
    (j : Fin p) {u v : Rat} (_hu : (u).abs ≤ R.M_β) (hv : (v).abs ≤ R.M_β) :
    B.penCoord j u - B.penCoord j v ≤
      (R.M_lam + R.M_ρ * R.M_β) * (u - v).abs + (R.M_ρ / 2) * ratSq (u - v) := by
  have hpos : ratPosPart u - ratPosPart v ≤ (u - v).abs := by
    unfold ratPosPart; rw [rat_abs_eq (u - v)]; split <;> split <;> split <;> grind
  have hneg : ratNegPart u - ratNegPart v ≤ (u - v).abs := by
    unfold ratNegPart; rw [rat_abs_eq (u - v)]; split <;> split <;> split <;> grind
  have hl1 : B.lamPos j * (ratPosPart u - ratPosPart v) +
      B.lamNeg j * (ratNegPart u - ratNegPart v) ≤ R.M_lam * (u - v).abs := by
    have hlp0 := (R.hlamNN j).1; have hln0 := (R.hlamNN j).2
    have h1 := Rat.mul_le_mul_of_nonneg_right (R.hlam j).1 (rat_abs_nonneg (u - v))
    have h2 := Rat.mul_le_mul_of_nonneg_right (R.hlam j).2 (rat_abs_nonneg (u - v))
    by_cases hu0 : 0 ≤ u
    · have hnu : ratNegPart u = 0 := by
        unfold ratNegPart; by_cases h : u ≤ 0 <;> simp only [h, ↓reduceIte] <;> grind
      have hnv : 0 ≤ ratNegPart v := by
        unfold ratNegPart; by_cases h : v ≤ 0 <;> simp only [h, ↓reduceIte] <;> grind
      have h3 := Rat.mul_le_mul_of_nonneg_left hpos hlp0
      have h4 := Rat.mul_nonneg hln0 hnv; rw [hnu]; grind
    · have hpu : ratPosPart u = 0 := by unfold ratPosPart; simp only [hu0, ↓reduceIte]
      have hpv : 0 ≤ ratPosPart v := by
        unfold ratPosPart; by_cases h : 0 ≤ v <;> simp only [h, ↓reduceIte] <;> grind
      have h3 := Rat.mul_le_mul_of_nonneg_left hneg hln0
      have h4 := Rat.mul_nonneg hlp0 hpv; rw [hpu]; grind
  have hquad : (B.rho j / 2) * (ratSq u - ratSq v) ≤
      R.M_ρ * R.M_β * (u - v).abs + (R.M_ρ / 2) * ratSq (u - v) := by
    have hexp : ratSq u - ratSq v = 2 * v * (u - v) + ratSq (u - v) := by unfold ratSq; grind
    have h1 : v * (u - v) ≤ R.M_β * (u - v).abs := by
      have ha := rat_le_abs (v * (u - v)); rw [rat_abs_mul] at ha
      have hb := rat_mul_le_mul (rat_abs_nonneg v) (rat_abs_nonneg (u - v)) hv Rat.le_refl; grind
    have h2 := Rat.mul_le_mul_of_nonneg_left (by rw [hexp]; grind :
      ratSq u - ratSq v ≤ 2 * R.M_β * (u - v).abs + ratSq (u - v))
      (rat_div_nonneg (B.hrho j) (by decide : (0 : Rat) < 2))
    have h3 := Rat.mul_le_mul_of_nonneg_right
      (rat_div_le_div_of_nonneg_right (R.hrhoHi j) (by decide : (0 : Rat) < 2))
      (by have := Rat.mul_nonneg R.hMβ (rat_abs_nonneg (u - v)); have := ratSq_nonneg (u -
        v); grind :
        0 ≤ 2 * R.M_β * (u - v).abs + ratSq (u - v))
    grind
  unfold BwenProblem.penCoord; grind

theorem l0CardDualMvK_pow2_bounds {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) :
    0 ≤ l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β ∧
    l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β ≤ pow2Z 644 ∧
    0 ≤ l0CardDualDvK n K Rg.M_X Rg.M_y Rg.M_β ∧
    l0CardDualDvK n K Rg.M_X Rg.M_y Rg.M_β ≤ pow2Z 616 := by
  have hBds := l0_card_regime_pow2_bounds Rg hpM
  have hMrHatLe := l0LeafMrHatK_le_card Rg hKp
  have hMrHatNN := l0LeafMrHatK_nonneg K Rg.hMy Rg.hMX Rg.hMβ
  have hMvNN : 0 ≤ l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β :=
    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMX) hMrHatNN
  have hn20 : (n : Rat) ≤ pow2Z 20 := by
    have h20 : pow2Z ((20 : Nat) : Int) = pow2Z 20 := rfl
    rw [← h20, pow2Z_ofNat_eq 20]
    exact Rat.natCast_le_natCast.mpr (by have := Rg.hDims.2.1; unfold bwenMaxDim at this; omega)
  have hMv636 : l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β ≤ pow2Z 636 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg Rg.hMX hn20 Rg.hNoOverflow.1 (c := 220) (by omega)
    have h2 : l0CardMrHat Rg ≤ pow2Z 416 := hBds.2.2.1
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMX) hMrHatNN h1
      (Rat.le_trans hMrHatLe h2) (c := 636) (by omega)
  have hDvNN : 0 ≤ l0CardDualDvK n K Rg.M_X Rg.M_y Rg.M_β := by
    unfold l0CardDualDvK
    have := Rat.mul_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64)
      (Rat.natCast_nonneg (a := n))) hMvNN
    have :=
      Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (by have := eta64_pos; grind : 0 ≤ 32 * eta64)
    grind
  have hDv616 : l0CardDualDvK n K Rg.M_X Rg.M_y Rg.M_β ≤ pow2Z 616 := by
    unfold l0CardDualDvK
    have h32n : 32 * (n : Rat) ≤ pow2Z 25 := by
      have h5 : (32 : Rat) = pow2Z 5 := by
        change (32 : Rat) = pow2Z ((5 : Nat) : Int); rw [pow2Z_ofNat_eq 5]; decide
      rw [h5]; exact pow2Z_mul_le (Rat.le_of_lt (pow2Z_pos 5)) Rat.natCast_nonneg Rat.le_refl hn20
        (c := 25) (by omega)
    have h32nNN : 0 ≤ 32 * (n : Rat) := by have := Rat.natCast_nonneg (a := n); grind
    have h1 := pow2Z_mul_le h32nNN (Rat.le_of_lt u64_pos) h32n (by unfold u64; exact Rat.le_refl)
      (c := -28) (by omega)
    have h2 := pow2Z_mul_le (Rat.mul_nonneg h32nNN (Rat.le_of_lt u64_pos)) hMvNN h1 hMv636
      (c := 608) (by omega)
    have h3 :=
      pow2Z_mul_le h32nNN (Rat.le_of_lt eta64_pos) h32n eta64_le_pow2Z (c := -1050) (by omega)
    exact pow2Z_sum_le h2 h3 (k := 608) (c := 616) (by omega) (by omega) (by omega)
  exact ⟨hMvNN, Rat.le_trans hMv636 (pow2Z_le_of_le (by omega)), hDvNN, hDv616⟩

theorem l0CardEpsCoordK_nonneg {n K : Nat} {M_X M_y M_β M_lam M_ρ cMin : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMρ : 0 ≤ M_ρ) (hcPos : 0 < cMin) :
    0 ≤ l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ cMin := by
  unfold l0CardEpsCoordK l0LeafCMax
  let MrK := l0LeafMrK K M_y M_X M_β
  let cMax := (n : Rat) * ratSq M_X + M_ρ
  let mg := (n : Rat) * ratSq M_X * M_β + (n : Rat) * M_X * MrK
  let dCol := 2 * (n : Rat) * (n : Rat) * u64 * ratSq M_X + 2 * (n : Rat) * eta64
  let dA := (1 + u64) * dCol + u64 * cMax
  let dDiag := (1 + u64) * dCol * M_β + u64 * (n : Rat) * ratSq M_X * M_β + eta64
  let dDot :=
    2 * (n : Rat) * (n : Rat) * u64 * M_X * l0LeafMrHatK K M_y M_X M_β + 2 * (n : Rat) * eta64
  let dC := (1 + u64) * (dDot + (n : Rat) * M_X * l0LeafDeltaRMaxK K M_y M_X M_β + dDiag) + u64 * mg
  change 0 ≤ ((2 + u64) * u64 * (mg + dC) + dC) / (cMin / 2) + mg * dA / ((cMin / 2) * cMin) + eta64
  have hmr : 0 ≤ MrK := l0LeafMrK_nonneg K hMy hMX hMβ
  have hmrH := l0LeafMrHatK_nonneg K hMy hMX hMβ
  have hdm := l0LeafDeltaRMaxK_nonneg K hMy hMX hMβ
  have hu := Rat.le_of_lt u64_pos; have he := Rat.le_of_lt eta64_pos
  have hn := Rat.natCast_nonneg (a := n)
  have hcmax : 0 ≤ cMax := by
    have := Rat.mul_nonneg hn (ratSq_nonneg M_X); dsimp only [cMax]; grind
  have hmg : 0 ≤ mg := by
    have := Rat.mul_nonneg (Rat.mul_nonneg hn (ratSq_nonneg M_X)) hMβ
    have := Rat.mul_nonneg (Rat.mul_nonneg hn hMX) hmr; dsimp only [mg]; grind
  have hdCol : 0 ≤ dCol := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 2 * (n : Rat)) hn) hu)
      (ratSq_nonneg M_X)
    have := Rat.mul_nonneg (by grind : 0 ≤ 2 * (n : Rat)) he; dsimp only [dCol]; grind
  have hdA : 0 ≤ dA := by
    have := Rat.mul_nonneg (by grind : 0 ≤ 1 + u64) hdCol
    have := Rat.mul_nonneg hu hcmax; dsimp only [dA]; grind
  have hdDiag : 0 ≤ dDiag := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 1 + u64) hdCol) hMβ
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hu hn) (ratSq_nonneg M_X)) hMβ
    dsimp only [dDiag]; grind
  have hdDot : 0 ≤ dDot := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (by grind : 0 ≤ 2 * (n : Rat)) hn) hu) hMX) hmrH
    have := Rat.mul_nonneg (by grind : 0 ≤ 2 * (n : Rat)) he; dsimp only [dDot]; grind
  have hdC : 0 ≤ dC := by
    have hdrift := Rat.mul_nonneg (Rat.mul_nonneg hn hMX) hdm
    have h1 :=
      Rat.mul_nonneg (by grind : 0 ≤ 1 + u64) (by grind : 0 ≤ dDot + (n : Rat) * M_X *
        l0LeafDeltaRMaxK K M_y M_X M_β + dDiag)
    have h2 := Rat.mul_nonneg hu hmg; dsimp only [dC]; grind
  have ht1 : 0 ≤ ((2 + u64) * u64 * (mg + dC) + dC) / (cMin / 2) := by
    refine rat_div_nonneg ?_ (rat_div_pos hcPos (by decide : (0 : Rat) < 2))
    have := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 2 + u64) hu) (by grind : 0 ≤ mg + dC)
    grind
  have ht2 := rat_div_nonneg (Rat.mul_nonneg hmg hdA)
    (rat_mul_pos (rat_div_pos hcPos (by decide : (0 : Rat) < 2)) hcPos)
  grind

theorem l0LeafPrimalFpErrK_nonneg (n K : Nat) {M_X M_y M_β M_lam M_ρ M_lam0 : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hMl0 : 0 ≤ M_lam0) : 0 ≤ l0LeafPrimalFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0 := by
  unfold l0LeafPrimalFpErrK
  let MrK := l0LeafMrK K M_y M_X M_β
  let Δr := (K : Rat) * (20 * u64 * MrK + 20 * eta64)
  let r2Max := ratSq (MrK + Δr)
  let fitRowErr := 2 * MrK * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
  let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
  let M_fit := (n : Rat) * r2Max + fitSumErr
  let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
  let M_pen1 := M_lam * M_β + (1 / 2) * M_ρ * ratSq M_β + M_lam0
  let penSumErr := (K : Rat) * (32 * u64 * M_pen1 + (32 + 4 * M_ρ) * eta64 +
    16 * u64 * ((K : Rat) * M_pen1) + 16 * eta64)
  let M_tot := (1 / 2) * M_fit + (K : Rat) * M_pen1 + halfFitErr + penSumErr
  change 0 ≤ halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64
  have hmr : 0 ≤ MrK := l0LeafMrK_nonneg K hMy hMX hMβ
  have hu := Rat.le_of_lt u64_pos; have he := Rat.le_of_lt eta64_pos
  have hn := Rat.natCast_nonneg (a := n); have hK := Rat.natCast_nonneg (a := K)
  have hdr : 0 ≤ Δr :=
    Rat.mul_nonneg hK (by have := Rat.mul_nonneg (by grind : 0 ≤ 20 * u64) hmr; grind)
  have hr2 : 0 ≤ r2Max := ratSq_nonneg _
  have hfr : 0 ≤ fitRowErr := by
    have := Rat.mul_nonneg hmr hdr; have := ratSq_nonneg Δr
    have := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) hr2; dsimp only [fitRowErr]; grind
  have hfs : 0 ≤ fitSumErr := by
    have := Rat.mul_nonneg hn hfr
    have h8 : 0 ≤ 8 * u64 * ((n : Rat) * r2Max) + 8 * eta64 := by
      have := Rat.mul_nonneg (by grind : 0 ≤ 8 * u64) (Rat.mul_nonneg hn hr2); grind
    have := Rat.mul_nonneg hn h8; dsimp only [fitSumErr]; grind
  have hmf : 0 ≤ M_fit := by have := Rat.mul_nonneg hn hr2; dsimp only [M_fit]; grind
  have hhf : 0 ≤ halfFitErr := by
    have := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) (by grind : 0 ≤ (1 / 2) * M_fit)
    dsimp only [halfFitErr]; grind
  have hmp : 0 ≤ M_pen1 := by
    have := Rat.mul_nonneg hMlam hMβ; have := Rat.mul_nonneg hMρ (ratSq_nonneg M_β)
    dsimp only [M_pen1]; grind
  have hps : 0 ≤ penSumErr := by
    refine Rat.mul_nonneg hK ?_
    have := Rat.mul_nonneg (by grind : 0 ≤ 32 * u64) hmp
    have := Rat.mul_nonneg (by grind : 0 ≤ 32 + 4 * M_ρ) he
    have := Rat.mul_nonneg (by grind : 0 ≤ 16 * u64) (Rat.mul_nonneg hK hmp); grind
  have hmt : 0 ≤ M_tot := by have := Rat.mul_nonneg hK hmp; dsimp only [M_tot]; grind
  have := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) hmt; grind

theorem l0CardDualFpErrK_nonneg (n K : Nat) {M_X M_y M_β M_lam M_ρ M_lam0 : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hMl0 : 0 ≤ M_lam0) : 0 ≤ l0CardDualFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0 := by
  unfold l0CardDualFpErrK l0CardDualConjDeltaK coordConjDeltaGen l0CardDualMvK l0CardDualDvK
  let MrH := l0LeafMrHatK K M_y M_X M_β
  let Mv := (n : Rat) * M_X * MrH
  let Dv := 32 * (n : Rat) * u64 * Mv + 32 * (n : Rat) * eta64
  let cj1 := M_β * (Mv + M_lam) + M_ρ * ratSq M_β
  let dC := 4 * M_β * Dv + 128 * u64 * cj1 + 128 * (M_β + M_ρ + 1) * eta64 + 128 * pow2Z (-870)
  let Mdf := (n : Rat) * (M_y * MrH + ratSq MrH)
  let Mcj := (K : Rat) * cj1
  let Ml0 := (K : Rat) * M_lam0
  let edf := 128 * ((n : Rat) + 1) * u64 * Mdf + 128 * ((n : Rat) + 1) * eta64
  let el0 := (K : Rat) * (8 * u64 * Ml0 + 8 * eta64)
  let ecj := 2 * (K : Rat) * dC + 64 * ((K : Rat) + 1) * u64 * Mcj + 64 * ((K : Rat) + 1) * eta64
  let M_base := Mdf + edf + Ml0 + el0
  change 0 ≤ edf + el0 + ecj + 4 * u64 * M_base + 4 * eta64 +
    4 * u64 * (M_base + Mcj + ecj) + 4 * eta64
  have hu := Rat.le_of_lt u64_pos; have he := Rat.le_of_lt eta64_pos
  have hn := Rat.natCast_nonneg (a := n); have hK := Rat.natCast_nonneg (a := K)
  have hmr : 0 ≤ MrH := l0LeafMrHatK_nonneg K hMy hMX hMβ
  have hmv : 0 ≤ Mv := Rat.mul_nonneg (Rat.mul_nonneg hn hMX) hmr
  have hdv : 0 ≤ Dv := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 32 * (n : Rat)) hu) hmv
    have := Rat.mul_nonneg (by grind : 0 ≤ 32 * (n : Rat)) he; dsimp only [Dv]; grind
  have hcj1 : 0 ≤ cj1 := by
    have := Rat.mul_nonneg hMβ (by grind : 0 ≤ Mv + M_lam)
    have := Rat.mul_nonneg hMρ (ratSq_nonneg M_β); dsimp only [cj1]; grind
  have hdc : 0 ≤ dC := by
    have := Rat.mul_nonneg (by grind : 0 ≤ 4 * M_β) hdv
    have := Rat.mul_nonneg (by grind : 0 ≤ 128 * u64) hcj1
    have := Rat.mul_nonneg (by grind : 0 ≤ 128 * (M_β + M_ρ + 1)) he
    have := pow2Z_pos (-870); dsimp only [dC]; grind
  have hmdf : 0 ≤ Mdf :=
    Rat.mul_nonneg hn (by have := Rat.mul_nonneg hMy hmr; have := ratSq_nonneg MrH; grind)
  have hmcj : 0 ≤ Mcj := Rat.mul_nonneg hK hcj1
  have hml0 : 0 ≤ Ml0 := Rat.mul_nonneg hK hMl0
  have hedf : 0 ≤ edf := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 128 * ((n : Rat) + 1)) hu) hmdf
    have := Rat.mul_nonneg (by grind : 0 ≤ 128 * ((n : Rat) + 1)) he; dsimp only [edf]; grind
  have hel0 : 0 ≤ el0 :=
    Rat.mul_nonneg hK (by have := Rat.mul_nonneg (by grind : 0 ≤ 8 * u64) hml0; grind)
  have hecj : 0 ≤ ecj := by
    have := Rat.mul_nonneg (by grind : 0 ≤ 2 * (K : Rat)) hdc
    have := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 64 * ((K : Rat) + 1)) hu) hmcj
    have := Rat.mul_nonneg (by grind : 0 ≤ 64 * ((K : Rat) + 1)) he; dsimp only [ecj]; grind
  have hmb : 0 ≤ M_base := by dsimp only [M_base]; grind
  have := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) hmb
  have := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) (by grind : 0 ≤ M_base + Mcj + ecj)
  grind

theorem l0CardNudgeErr_nonneg {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B) :
    0 ≤ l0CardNudgeErr Rg := by
  unfold l0CardNudgeErr
  have hn := Rat.natCast_nonneg (a := n); have hp := Rat.natCast_nonneg (a := p)
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 2 * (n : Rat)) hn)
    (Rat.le_of_lt u64_pos)) (Rat.mul_nonneg Rg.hMX (l0LeafMrHat_nonneg Rg))
  have h2 := Rat.mul_nonneg (by grind : 0 ≤ 2 * (n : Rat)) (Rat.le_of_lt eta64_pos)
  have hdr0 : 0 ≤ l0LeafDeltaR0 Rg := by
    unfold l0LeafDeltaR0
    have h4 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 4 * (p : Rat))
      (Rat.le_of_lt u64_pos)) Rg.M_r_nonneg
    have he := Rat.mul_nonneg (by grind : 0 ≤ 4 * (p : Rat)) (Rat.le_of_lt eta64_pos)
    grind
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg hn Rg.hMX) hdr0
  exact Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p + 1); grind)
    (by grind)) Rg.hMβ

theorem leaf_obj_sub_of_supported {n p K : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) (a : Fin p → NodeState)
    (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {β1 β2 : RVec p} (h1 : (leafBwenProb P a).BoxFeas β1) (h2 : (leafBwenProb P a).BoxFeas β2)
    {eps : Rat} (heps : 0 ≤ eps)
    (hdiff : ∀ j : Fin p, a j = .fixed1 → (β1 j - β2 j).abs ≤ eps) :
    let B_a := leafBwenProb P a
    let MrK := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
    let G1 := (n : Rat) * Rg.M_X * MrK + Rg.M_lam + Rg.M_ρ * Rg.M_β
    B_a.obj β1 - B_a.obj β2 ≤
      ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ) / 2) * ratSq eps +
        (K : Rat) * G1 * eps := by
  intro B_a MrK G1
  have hS1 := leafBoxFeas_supportedOn P a hleaf h1
  have hS2 := leafBoxFeas_supportedOn P a hleaf h2
  have hSubS := supportedOn_vecSub hS1 hS2
  have hLmax : ∀ j : Fin p, leafSupportMask a j = true → P.colSq j ≤ (n : Rat) * ratSq Rg.M_X := by
    intro j _; unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq Rg.M_X]; simp [Rg.hMX,
      Rg.hX i j])
  have hNormD : normSq (vecSub β1 β2) ≤ (K : Rat) * ratSq eps := by
    unfold normSq vecSub
    have hs := finSum_le (f := fun j : Fin p => ratSq (β1 j - β2 j))
      (g := fun j : Fin p => if a j == .fixed1 then ratSq eps else 0) fun j => by
        cases ha : a j with
        | undec => exact absurd ha (hleaf j)
        | fixed0 =>
          have h01 := hS1 j (by unfold leafSupportMask; rw [ha]; rfl)
          have h02 := hS2 j (by unfold leafSupportMask; rw [ha]; rfl)
          rw [h01, h02]; unfold ratSq; simp only [Rat.sub_self, Rat.mul_zero, beq_iff_eq,
            reduceCtorEq, ↓reduceIte]; exact Rat.le_refl
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte]
          exact rat_sq_le_sq_of_abs_le (a := β1 j - β2 j) (b := eps)
            (by rw [rat_abs_eq eps]; simp only [heps, ↓reduceIte]; exact hdiff j ha)
    rw [finSum_ite_bool_const] at hs
    have := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K))
      (ratSq_nonneg eps)
    grind
  have hMv : normSq (vecSub (B_a.matVec β1) (B_a.matVec β2)) ≤
      (K : Rat) * ((n : Rat) * ratSq Rg.M_X) * normSq (vecSub β1 β2) := by
    have heq : vecSub (B_a.matVec β1) (B_a.matVec β2) = P.matVec (vecSub β1 β2) :=
      funext fun _ => by
      unfold vecSub BwenProblem.matVec; rw [← finSum_sub]
      exact finSum_congr fun _ => by dsimp only [B_a, leafBwenProb]; grind
    rw [heq]
    exact normSq_matVec_le_of_supportedOn P hcard
      (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg Rg.M_X)) hLmax hSubS
  have hSupp2 : supportCount β2 ≤ K := by
    refine Nat.le_trans (finCount_le fun j hj => ?_) hcard
    cases ha : a j with
    | fixed1 => rfl
    | undec => exact absurd ha (hleaf j)
    | fixed0 =>
      have h02 := hS2 j (by unfold leafSupportMask; rw [ha]; rfl); simp [h02] at hj
  have hExp := B_a.obj_sub_expansion β1 β2
  have hPenLin : finSum (fun j => B_a.penCoord j (β1 j) - B_a.penCoord j (β2 j)) -
      finSum (fun j => B_a.corr β2 j * (β1 j - β2 j)) ≤
      (K : Rat) * (Rg.M_ρ / 2) * ratSq eps + (K : Rat) * G1 * eps := by
    rw [← finSum_sub]
    have hs := finSum_le
      (f := fun j => B_a.penCoord j (β1 j) - B_a.penCoord j (β2 j) - B_a.corr β2 j * (β1 j - β2 j))
      (g := fun j => if a j == .fixed1 then (Rg.M_ρ / 2) * ratSq eps + G1 * eps else 0) fun j => by
        cases ha : a j with
        | undec => exact absurd ha (hleaf j)
        | fixed0 =>
          have h01 := hS1 j (by unfold leafSupportMask; rw [ha]; rfl)
          have h02 := hS2 j (by unfold leafSupportMask; rw [ha]; rfl)
          rw [h01, h02]; simp only [Rat.sub_self, Rat.mul_zero, beq_iff_eq, reduceCtorEq,
            ↓reduceIte]; exact Rat.le_refl
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte]
          have hd := hdiff j ha
          have hcorr : (B_a.corr β2 j).abs ≤ (n : Rat) * Rg.M_X * MrK := by
            unfold BwenProblem.corr dot BwenProblem.col; refine Rat.le_trans (finSum_abs_le_l1 _) ?_
            unfold l1Norm
            have hc : (n : Rat) * Rg.M_X * MrK = (n : Rat) * (Rg.M_X * MrK) := by grind
            rw [hc, ← finSum_const (n := n)]
            exact finSum_le fun i => by
              rw [rat_abs_mul]
              exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i j)
                (leaf_res_abs_le_MrK (leafRegimeOf P Rg a) h2 hSupp2 i)
          have hlin1 : -(B_a.corr β2 j * (β1 j - β2 j)) ≤ (n : Rat) * Rg.M_X * MrK * eps := by
            have h1' := rat_neg_le_abs (B_a.corr β2 j * (β1 j - β2 j))
            rw [rat_abs_mul] at h1'
            have h2' := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hcorr hd; grind
          have hpen1 : B_a.penCoord j (β1 j) - B_a.penCoord j (β2 j) ≤
              (Rg.M_lam + Rg.M_ρ * Rg.M_β) * eps + (Rg.M_ρ / 2) * ratSq eps := by
            have hpl := card_penCoord_diff_le B_a (leafRegimeOf P Rg a) j
              ((leafRegimeOf P Rg a).boxFeas_abs_le h1 j) ((leafRegimeOf P Rg a).boxFeas_abs_le h2
                j)
            dsimp only [leafRegimeOf] at hpl
            have hm1 := Rat.mul_le_mul_of_nonneg_left hd (by
              have := Rg.hMlam; have := Rat.mul_nonneg Rg.hMρ Rg.hMβ; grind :
              0 ≤ Rg.M_lam + Rg.M_ρ * Rg.M_β)
            have hm2 := Rat.mul_le_mul_of_nonneg_left
              (rat_sq_le_sq_of_abs_le (a := β1 j - β2 j) (b := eps)
                (by rw [rat_abs_eq eps]; simp only [heps, ↓reduceIte]; exact hd))
              (rat_div_nonneg Rg.hMρ (by decide : (0 : Rat) < 2))
            grind
          dsimp only [G1]; grind
    rw [finSum_ite_bool_const] at hs
    have hnn : 0 ≤ (Rg.M_ρ / 2) * ratSq eps + G1 * eps := by
      have h1' :=
        Rat.mul_nonneg (rat_div_nonneg Rg.hMρ (by decide : (0 : Rat) < 2)) (ratSq_nonneg eps)
      have h2' := Rat.mul_nonneg (by
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) Rg.hMX)
          (l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ)
        have := Rg.hMlam; have := Rat.mul_nonneg Rg.hMρ Rg.hMβ; grind : 0 ≤ G1) heps
      grind
    have := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K)) hnn
    grind
  have hmv2 := Rat.mul_le_mul_of_nonneg_left hNormD
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := K))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg Rg.M_X)))
  grind

/-! ## 3. RN-Even Support-`K` Coordinate & Residual Steps (`ρ > 0` AND `ρ = 0` Pure BSS!) -/

private theorem l0_card_k_delta_abs_bound {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (j : Fin p) {β : RVec p} {boldW bnewW deltaW : BitVec 64}
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hbnewF : f64IsFinite bnewW = true) (hβjAbs : (β j).abs ≤ R.M_β)
    (hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j)
    (hdeltaRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW) :
    let adW := deltaW &&& 0x7FFFFFFFFFFFFFFF#64
    f64IsFinite deltaW = true ∧ f64IsFinite adW = true ∧
    (1 - u64) * (f64ValRat bnewW - β j).abs ≤ f64ValRat adW := by
  have ⟨hdNN, hdNO⟩ := fsub_nearestOrOverflow hboldF hbnewF
  have hdEq : deltaW = f64Sub boldW bnewW := floatResultRel_eq_pack_of_res_not_nan hdeltaRel hdNN
  have hbnewAbs : (f64ValRat bnewW).abs ≤ R.M_β := by
    have h1 := (rat_abs_le_iff.mp (R.hbox j).1).1; have h2 := (rat_abs_le_iff.mp (R.hbox j).2).2
    exact rat_abs_le_iff.mpr ⟨Rat.le_trans h1 hbnewBox.1, Rat.le_trans hbnewBox.2 h2⟩
  have hdF : f64IsFinite deltaW = true := by
    rw [hdEq]; refine f64IsFinite_of_nearestOrOverflow_lt hdNO ?_
    have ht := rat_abs_add_le (f64ValRat boldW) (-f64ValRat bnewW)
    rw [rat_abs_neg, hboldV, show β j + -f64ValRat bnewW = β j - f64ValRat bnewW by grind] at ht
    have h201 : 2 * R.M_β ≤ pow2Z 201 := by
      have h := R.hNoOverflow.2.2.1; rw [show (201 : Int) = 200 + 1 by omega, pow2Z_add_one]; grind
    exact pow2Z_le_lt_maxFinP (Rat.le_trans (by rw [hboldV]; grind) h201) (by omega)
  have hdRelErr := fsub_exact_subnormal_relErr hboldF hbnewF (hdEq ▸ hdF)
  rw [← hdEq, hboldV] at hdRelErr
  have hsym : (β j - f64ValRat bnewW).abs = (f64ValRat bnewW - β j).abs := by
    rw [show β j - f64ValRat bnewW = -(f64ValRat bnewW - β j) by grind, rat_abs_neg]
  have htri := rat_abs_add_le (f64ValRat deltaW) (β j - f64ValRat bnewW - f64ValRat deltaW)
  rw [show f64ValRat deltaW + (β j - f64ValRat bnewW - f64ValRat deltaW) =
    β j - f64ValRat bnewW by grind] at htri
  have hsym2 : (β j - f64ValRat bnewW - f64ValRat deltaW).abs =
      (f64ValRat deltaW - (β j - f64ValRat bnewW)).abs := by
    rw [show β j - f64ValRat bnewW - f64ValRat deltaW =
      -(f64ValRat deltaW - (β j - f64ValRat bnewW)) by grind, rat_abs_neg]
  refine ⟨hdF, by rw [f64IsFinite_fabs]; exact hdF, ?_⟩
  rw [f64ValRat_fabs]; grind

private theorem l0_card_k_mg_dck_le {n p K : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hKp : K ≤ p) :
    let MrK := l0LeafMrK K R.M_y R.M_X R.M_β
    let dMaxK := l0LeafDeltaRMaxK K R.M_y R.M_X R.M_β
    let MrHatK := l0LeafMrHatK K R.M_y R.M_X R.M_β
    let mgK := (n : Rat) * ratSq R.M_X * R.M_β + (n : Rat) * R.M_X * MrK
    let dDotK := 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * MrHatK + 2 * (n : Rat) * eta64
    let dDriftK := (n : Rat) * R.M_X * dMaxK
    let dCK := (1 + u64) * (dDotK + dDriftK + R.δ_diag) + u64 * mgK
    mgK ≤ R.M_g ∧ dDotK ≤ l0CardDeltaDot R ∧ dDriftK ≤ l0CardDeltaDrift R ∧
      dCK ≤ l0CardDeltaC R := by
  intro MrK dMaxK MrHatK mgK dDotK dDriftK dCK
  have hMrKLe : MrK ≤ R.M_r := l0LeafMrK_le_Mr R hKp
  have hDMaxKLe : dMaxK ≤ l0CardDeltaRMax R := l0LeafDeltaRMaxK_le_card R hKp
  have hMrHatKLe : MrHatK ≤ l0CardMrHat R := l0LeafMrHatK_le_card R hKp
  have hMgKLe : mgK ≤ R.M_g := by
    dsimp only [mgK]; unfold BwenBoxRegime.M_g
    have := Rat.mul_le_mul_of_nonneg_left hMrKLe
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX); grind
  have hDDotKLe : dDotK ≤ l0CardDeltaDot R := by
    dsimp only [dDotK]; unfold l0CardDeltaDot
    have h2n : 0 ≤ 2 * (n : Rat) := by have := Rat.natCast_nonneg (a := n); grind
    have := Rat.mul_le_mul_of_nonneg_left hMrHatKLe
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg h2n (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos)) R.hMX)
    grind
  have hDDriftKLe : dDriftK ≤ l0CardDeltaDrift R := by
    dsimp only [dDriftK]; unfold l0CardDeltaDrift
    exact Rat.mul_le_mul_of_nonneg_left hDMaxKLe (Rat.mul_nonneg Rat.natCast_nonneg R.hMX)
  have hDCKLe : dCK ≤ l0CardDeltaC R := by
    dsimp only [dCK]; unfold l0CardDeltaC
    have h1 := Rat.mul_le_mul_of_nonneg_left (by grind :
      dDotK + dDriftK + R.δ_diag ≤ l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag)
      (by have := u64_pos; grind : 0 ≤ 1 + u64)
    have h2 := Rat.mul_le_mul_of_nonneg_left hMgKLe (Rat.le_of_lt u64_pos)
    grind
  exact ⟨hMgKLe, hDDotKLe, hDDriftKLe, hDCKLe⟩

/-- **Support-`K` RN-Even Coordinate Step (`<= std3`):** Works for BOTH `ρ > 0` (`cMin = Rg.ρMin`)
AND `ρ = 0` Pure BSS RSC (`cMin = μK` via `rsc_colSq_ge_mu`)! -/
theorem l0_card_k_coord_curv_g_prox {n p K : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) {cMin : Rat} (hcPos : 0 < cMin)
    (hc200 : pow2Z (-200) ≤ cMin) {t : Nat} (ht : t ≤ K)
    {β : RVec p} (j : Fin p) (hβBox : B.BoxFeas β) (hSupp : supportCount β ≤ K)
    (hcurvLoJ : cMin ≤ B.curv j)
    {rVec : RVec n} (hrDrift : ∀ i : Fin n, (rVec i - B.res β i).abs ≤
      l0CardDriftK K t R.M_y R.M_X R.M_β)
    {x2W xrW rhoW boldW lpW lnW loW hiW curvW x2bW gW : BitVec 64}
    (hx2F : f64IsFinite x2W = true) (hx2NN : 0 ≤ f64ValRat x2W)
    (hx2Err : (f64ValRat x2W - B.colSq j).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i : Fin n => (B.X i j * B.X i j).abs) +
        2 * (n : Rat) * eta64)
    (hxrF : f64IsFinite xrW = true)
    (hxrErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i : Fin n => (B.X i j * rVec i).abs) +
        2 * (n : Rat) * eta64)
    (hrhoF : f64IsFinite rhoW = true) (hrhoV : f64ValRat rhoW = B.rho j)
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hlpF : f64IsFinite lpW = true) (hlpV : f64ValRat lpW = B.lamPos j)
    (hlnF : f64IsFinite lnW = true) (hlnV : f64ValRat lnW = B.lamNeg j)
    (hloF : f64IsFinite loW = true) (hloV : f64ValRat loW = B.lo j)
    (hhiF : f64IsFinite hiW = true) (hhiV : f64ValRat hiW = B.hi j)
    (hcurvRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2W) (unpackFloat .d rhoW)) curvW)
    (hx2bRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x2W) (unpackFloat .d boldW)) x2bW)
    (hgRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2bW) (unpackFloat .d xrW)) gW) :
    (f64IsFinite curvW = true ∧ cMin / 2 ≤ f64ValRat curvW ∧ 0 < f64ValRat curvW ∧
      (f64ValRat curvW - B.curv j).abs ≤ R.δ_a) ∧
    (f64IsFinite x2bW = true ∧ f64IsFinite gW = true) ∧
    (∀ (xuncW bnewW : BitVec 64),
      (f64ValRat lpW < f64ValRat gW → ∃ numW : BitVec 64,
        floatResultRel .d (UnpackedFloat.sub .binary64
          (unpackFloat .d gW) (unpackFloat .d lpW)) numW ∧
        floatResultRel .d (UnpackedFloat.div .binary64
          (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) →
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW → ∃ numW : BitVec 64,
        floatResultRel .d (UnpackedFloat.add .binary64
          (unpackFloat .d gW) (unpackFloat .d lnW)) numW ∧
        floatResultRel .d (UnpackedFloat.div .binary64
          (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) →
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) → xuncW = 0#64) →
      (bnewW = if fcmpLeaf .gt .d (if fcmpLeaf .lt .d xuncW loW then loW else xuncW) hiW
               then hiW else (if fcmpLeaf .lt .d xuncW loW then loW else xuncW)) →
      f64IsFinite xuncW = true ∧ f64IsFinite bnewW = true ∧
      B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j ∧
      (f64ValRat bnewW - B.coordTarget β j).abs ≤
        l0CardEpsCoordK n K R.M_X R.M_y R.M_β R.M_lam R.M_ρ cMin ∧
      ∀ (deltaW : BitVec 64),
        floatResultRel .d (UnpackedFloat.sub .binary64
          (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW →
        let adW := deltaW &&& 0x7FFFFFFFFFFFFFFF#64
        f64IsFinite deltaW = true ∧ f64IsFinite adW = true ∧
        (1 - u64) * (f64ValRat bnewW - β j).abs ≤ f64ValRat adW) := by
  have hBds := l0_card_regime_pow2_bounds R hpM
  have ⟨_, _, _, hnMX2_420, hcmax421, hδcol389, hMg634, hsum619, _, hMgdc635⟩ := hBds
  let MrK := l0LeafMrK K R.M_y R.M_X R.M_β
  let dMaxK := l0LeafDeltaRMaxK K R.M_y R.M_X R.M_β
  let MrHatK := l0LeafMrHatK K R.M_y R.M_X R.M_β
  let mgK := (n : Rat) * ratSq R.M_X * R.M_β + (n : Rat) * R.M_X * MrK
  let dDotK := 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * MrHatK + 2 * (n : Rat) * eta64
  let dDriftK := (n : Rat) * R.M_X * dMaxK
  let dCK := (1 + u64) * (dDotK + dDriftK + R.δ_diag) + u64 * mgK
  have ⟨hMgKLe, hDDotKLe, hDDriftKLe, hDCKLe⟩ := l0_card_k_mg_dck_le R hKp
  have hcolLe : B.colSq j ≤ (n : Rat) * ratSq R.M_X := by
    unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq R.M_X]; simp [R.hMX,
      R.hX i j])
  have hcolAbsEq : finSum (fun i : Fin n => (B.X i j * B.X i j).abs) = B.colSq j := by
    unfold BwenProblem.colSq normSq BwenProblem.col
    refine finSum_congr fun i => ?_
    have hnn : 0 ≤ B.X i j * B.X i j := ratSq_nonneg (B.X i j)
    rw [rat_abs_eq, ite_eq_left hnn]; rfl
  have hx2δcol : (f64ValRat x2W - B.colSq j).abs ≤ R.δ_col := by
    rw [hcolAbsEq] at hx2Err; unfold BwenBoxRegime.δ_col
    have hm := Rat.mul_le_mul_of_nonneg_left hcolLe
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos))
    grind
  have hcurvLe : B.curv j ≤ R.c_max := by
    unfold BwenProblem.curv BwenBoxRegime.c_max; have := R.hrhoHi j; grind
  have hcurvSumNN : 0 ≤ f64ValRat x2W + f64ValRat rhoW := by rw [hrhoV]; have := B.hrho j; grind
  have hcurvSumLe : f64ValRat x2W + f64ValRat rhoW ≤ R.c_max + R.δ_col := by
    rw [hrhoV]; unfold BwenProblem.curv at hcurvLe; rw [rat_abs_le_iff] at hx2δcol; grind
  have ⟨hcurvNN, hcurvNO⟩ := fadd_nearestOrOverflow hx2F hrhoF
  have hcurvEq : curvW = f64Add x2W rhoW := floatResultRel_eq_pack_of_res_not_nan hcurvRel hcurvNN
  have hcurvF : f64IsFinite curvW = true := by
    rw [hcurvEq]; refine f64IsFinite_of_nearestOrOverflow_lt hcurvNO ?_
    rw [rat_abs_eq, ite_eq_left hcurvSumNN]
    exact pow2Z_le_lt_maxFinP (Rat.le_trans hcurvSumLe (pow2Z_sum_le hcmax421 hδcol389 (k := 421)
      (c := 422) (by omega) (by omega) (by omega))) (by omega)
  have hcurvRelErr := fadd_exact_subnormal_relErr hx2F hrhoF (hcurvEq ▸ hcurvF)
  rw [← hcurvEq, rat_abs_eq (f64ValRat x2W + f64ValRat rhoW), ite_eq_left hcurvSumNN] at hcurvRelErr
  have hcurvLo : cMin / 2 ≤ f64ValRat curvW := by
    have hn20 : (n : Rat) ≤ pow2Z 20 := by
      have h20 : pow2Z ((20 : Nat) : Int) = pow2Z 20 := rfl
      rw [← h20, pow2Z_ofNat_eq 20]
      exact Rat.natCast_le_natCast.mpr (by have := R.hDims.2.1; unfold bwenMaxDim at this; omega)
    have h2n : 2 * (n : Rat) ≤ pow2Z 21 := by
      have h21 : pow2Z 21 = 2 * pow2Z 20 := by rw [show (21 : Int) = 20 + 1 by omega, pow2Z_add_one]
      grind
    have h2nu : 2 * (n : Rat) * u64 ≤ 1 / 4 := by
      have hm := pow2Z_mul_le (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 2 * (n : Rat))
        (Rat.le_of_lt u64_pos) h2n (by unfold u64; exact Rat.le_refl) (c := -32) (by omega)
      have hle : pow2Z (-32) ≤ pow2Z (-2) := pow2Z_le_of_le (by omega)
      have h4 : pow2Z ((2 : Nat) : Int) * pow2Z (-2) = 1 := by rw [← pow2Z_add]; exact pow2Z_zero
      rw [pow2Z_ofNat_eq 2] at h4
      have : ((2 ^ 2 : Nat) : Rat) = 4 := by decide
      rw [this] at h4; grind
    have h2ne : 2 * (n : Rat) * eta64 ≤ (1 / 8) * cMin := by
      have hm := pow2Z_mul_le (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 2 * (n : Rat))
        (Rat.le_of_lt eta64_pos) h2n eta64_le_pow2Z (c := -1054) (by omega)
      have hle : pow2Z (-1054) ≤ pow2Z (-203) := pow2Z_le_of_le (by omega)
      have h8 : pow2Z (-200) = 8 * pow2Z (-203) := by
        rw [show (-200 : Int) = (-201) + 1 by omega, pow2Z_add_one,
          show (-201 : Int) = (-202) + 1 by omega, pow2Z_add_one,
          show (-202 : Int) = (-203) + 1 by omega, pow2Z_add_one]; grind
      grind
    have hcolNN : 0 ≤ B.colSq j := normSq_nonneg _
    have hx2Ge : (3 / 4) * B.colSq j - 2 * (n : Rat) * eta64 ≤ f64ValRat x2W := by
      rw [rat_abs_le_iff] at hx2Err
      have hm := Rat.mul_le_mul_of_nonneg_right h2nu hcolNN; grind
    have hsumGe : (5 / 8) * cMin ≤ f64ValRat x2W + f64ValRat rhoW := by
      rw [hrhoV]; unfold BwenProblem.curv at hcurvLoJ; have := B.hrho j; grind
    have h1u : (4 / 5 : Rat) ≤ 1 - u64 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
    have hm :=
      rat_mul_le_mul (by grind : (0 : Rat) ≤ 4 / 5) (by grind : 0 ≤ (5 / 8) * cMin) h1u hsumGe
    rw [rat_abs_le_iff] at hcurvRelErr; grind
  have hcurvPos : 0 < f64ValRat curvW := by grind
  have hcurvErr : (f64ValRat curvW - B.curv j).abs ≤ R.δ_a := by
    have htri := rat_abs_add_le (f64ValRat curvW - (f64ValRat x2W + f64ValRat rhoW))
      ((f64ValRat x2W + f64ValRat rhoW) - B.curv j)
    rw [show f64ValRat curvW - (f64ValRat x2W + f64ValRat rhoW) +
      ((f64ValRat x2W + f64ValRat rhoW) - B.curv j) = f64ValRat curvW - B.curv j by grind,
      show (f64ValRat x2W + f64ValRat rhoW) - B.curv j = f64ValRat x2W - B.colSq j by
        rw [hrhoV]; unfold BwenProblem.curv; grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_left hcurvSumLe (Rat.le_of_lt u64_pos)
    unfold BwenBoxRegime.δ_a; grind
  have hδtLe : l0CardDriftK K t R.M_y R.M_X R.M_β ≤ dMaxK :=
    l0CardDriftK_le_max R.hMy R.hMX R.hMβ (by omega) ht
  have hrHat : ∀ i : Fin n, (rVec i).abs ≤ MrHatK := fun i => by
    have htri := rat_abs_add_le (rVec i - B.res β i) (B.res β i)
    rw [show rVec i - B.res β i + B.res β i = rVec i by grind] at htri
    have hres := leaf_res_abs_le_MrK R hβBox hSupp i
    have hd := hrDrift i; dsimp only [MrHatK]; unfold l0LeafMrHatK; grind
  have hxrAbsSum : finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤
      (n : Rat) * R.M_X * MrHatK := by
    have hc : (n : Rat) * R.M_X * MrHatK = (n : Rat) * (R.M_X * MrHatK) := by grind
    rw [hc, ← finSum_const (n := n)]
    exact finSum_le fun i => by
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hrHat i)
  have hxrDotErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤ dDotK := by
    dsimp only [dDotK]
    have hm := Rat.mul_le_mul_of_nonneg_left hxrAbsSum
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos))
    grind
  have hxrDriftErr : (dot (B.col j) rVec - B.corr β j).abs ≤ dDriftK := by
    unfold BwenProblem.corr dot BwenProblem.col; dsimp only [dDriftK]
    have heq : finSum (fun i => B.X i j * rVec i) - finSum (fun i => B.X i j * B.res β i) =
        finSum (fun i => B.X i j * (rVec i - B.res β i)) := by
      have h1 := finSum_sub (fun i => B.X i j * rVec i) (fun i => B.X i j * B.res β i)
      rw [← h1]; exact finSum_congr fun i => by grind
    rw [heq]; refine Rat.le_trans (finSum_abs_le_l1 _) ?_; unfold l1Norm
    have hc : (n : Rat) * R.M_X * dMaxK = (n : Rat) * (R.M_X * dMaxK) := by grind
    rw [hc, ← finSum_const (n := n)]
    exact finSum_le fun i => by
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
        (Rat.le_trans (hrDrift i) hδtLe)
  have hβjAbs : (β j).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hx2Le : f64ValRat x2W ≤ (n : Rat) * ratSq R.M_X + R.δ_col := by
    rw [rat_abs_le_iff] at hx2δcol; grind
  have hx2bProdAbs : (f64ValRat x2W * f64ValRat boldW).abs ≤
      ((n : Rat) * ratSq R.M_X + R.δ_col) * R.M_β := by
    rw [rat_abs_mul, hboldV, rat_abs_eq (f64ValRat x2W), ite_eq_left hx2NN]
    exact rat_mul_le_mul hx2NN (rat_abs_nonneg _) hx2Le hβjAbs
  have ⟨hx2bNN, hx2bNO⟩ := fmul_nearestOrOverflow hx2F hboldF
  have hx2bEq : x2bW = f64Mul x2W boldW := floatResultRel_eq_pack_of_res_not_nan hx2bRel hx2bNN
  have hx2bF : f64IsFinite x2bW = true := by
    rw [hx2bEq]; refine f64IsFinite_of_nearestOrOverflow_lt hx2bNO ?_
    have h1 :=
      pow2Z_sum_le hnMX2_420 hδcol389 (k := 420) (c := 421) (by omega) (by omega) (by omega)
    have hnn : 0 ≤ (n : Rat) * ratSq R.M_X + R.δ_col := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X)
      have := R.δ_col_nonneg; grind
    have h2 := pow2Z_mul_le hnn R.hMβ h1 R.hNoOverflow.2.2.1 (c := 621) (by omega)
    exact pow2Z_le_lt_maxFinP (Rat.le_trans hx2bProdAbs h2) (by omega)
  have hx2bMix := fmul_mixedRnErr hx2F hboldF (hx2bEq ▸ hx2bF)
  unfold MixedRnErr at hx2bMix; rw [← hx2bEq] at hx2bMix
  have hx2bDiagErr : (f64ValRat x2bW - B.colSq j * β j).abs ≤ R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat x2bW - f64ValRat x2W * f64ValRat boldW)
      (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j)
    rw [show f64ValRat x2bW - f64ValRat x2W * f64ValRat boldW +
      (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j) = f64ValRat x2bW - B.colSq j * β j
      by grind] at htri
    have hdiff : (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j).abs ≤ R.δ_col * R.M_β := by
      rw [hboldV, show f64ValRat x2W * β j - B.colSq j * β j =
        (f64ValRat x2W - B.colSq j) * β j by grind, rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hx2δcol hβjAbs
    have hm := Rat.mul_le_mul_of_nonneg_left hx2bProdAbs (Rat.le_of_lt u64_pos)
    unfold BwenBoxRegime.δ_diag; grind
  have hgExAbs : (B.colSq j * β j + B.corr β j).abs ≤ mgK := by
    have htri := rat_abs_add_le (B.colSq j * β j) (B.corr β j)
    have h1 : (B.colSq j * β j).abs ≤ (n : Rat) * ratSq R.M_X * R.M_β := by
      have hcsNN : 0 ≤ B.colSq j := normSq_nonneg _
      rw [rat_abs_mul, rat_abs_eq (B.colSq j), ite_eq_left hcsNN]
      exact rat_mul_le_mul hcsNN (rat_abs_nonneg _) hcolLe hβjAbs
    have h2 : (B.corr β j).abs ≤ (n : Rat) * R.M_X * MrK := by
      unfold BwenProblem.corr dot BwenProblem.col; refine Rat.le_trans (finSum_abs_le_l1 _) ?_
      unfold l1Norm
      have hc : (n : Rat) * R.M_X * MrK = (n : Rat) * (R.M_X * MrK) := by grind
      rw [hc, ← finSum_const (n := n)]
      exact finSum_le fun i => by
        rw [rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
          (leaf_res_abs_le_MrK R hβBox hSupp i)
    dsimp only [mgK]; grind
  have hgSumErr : (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j)).abs ≤
      dDotK + dDriftK + R.δ_diag := by
    have h1 := rat_abs_add_le (f64ValRat xrW - dot (B.col j) rVec) (dot (B.col j) rVec - B.corr β j)
    have h2 := rat_abs_add_le (f64ValRat xrW - B.corr β j) (f64ValRat x2bW - B.colSq j * β j)
    rw [show f64ValRat xrW - dot (B.col j) rVec + (dot (B.col j) rVec - B.corr β j) =
      f64ValRat xrW - B.corr β j by grind] at h1
    rw [show f64ValRat xrW - B.corr β j + (f64ValRat x2bW - B.colSq j * β j) =
      f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j) by grind] at h2
    grind
  have hgSumAbs : (f64ValRat x2bW + f64ValRat xrW).abs ≤ mgK + (dDotK + dDriftK + R.δ_diag) := by
    have ht := rat_abs_add_le (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j))
      (B.colSq j * β j + B.corr β j)
    rw [show f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j) +
      (B.colSq j * β j + B.corr β j) = f64ValRat x2bW + f64ValRat xrW by grind] at ht
    grind
  have ⟨hgNN, hgNO⟩ := fadd_nearestOrOverflow hx2bF hxrF
  have hgEq : gW = f64Add x2bW xrW := floatResultRel_eq_pack_of_res_not_nan hgRel hgNN
  have hgF : f64IsFinite gW = true := by
    rw [hgEq]; refine f64IsFinite_of_nearestOrOverflow_lt hgNO ?_
    exact pow2Z_le_lt_maxFinP (Rat.le_trans (by grind : (f64ValRat x2bW + f64ValRat xrW).abs ≤
      R.M_g + (l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag))
      (pow2Z_sum_le hMg634 hsum619 (k := 636) (c := 637) (by omega) (by omega) (by omega)))
      (by omega)
  have hgRelErr := fadd_exact_subnormal_relErr hx2bF hxrF (hgEq ▸ hgF)
  rw [← hgEq] at hgRelErr
  have hgErr : (f64ValRat gW - (B.colSq j * β j + B.corr β j)).abs ≤ dCK := by
    have ht := rat_abs_add_le (f64ValRat gW - (f64ValRat x2bW + f64ValRat xrW))
      (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j))
    rw [show f64ValRat gW - (f64ValRat x2bW + f64ValRat xrW) +
      (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j)) =
      f64ValRat gW - (B.colSq j * β j + B.corr β j) by grind] at ht
    have hm := Rat.mul_le_mul_of_nonneg_left hgSumAbs (Rat.le_of_lt u64_pos)
    dsimp only [dCK]; grind
  have hgAbsLe : (f64ValRat gW).abs ≤ mgK + dCK := by
    have ht := rat_abs_add_le (f64ValRat gW - (B.colSq j * β j + B.corr β j))
      (B.colSq j * β j + B.corr β j)
    rw [show f64ValRat gW - (B.colSq j * β j + B.corr β j) + (B.colSq j * β j + B.corr β j) =
      f64ValRat gW by grind] at ht
    grind
  refine ⟨⟨hcurvF, hcurvLo, hcurvPos, hcurvErr⟩, ⟨hx2bF, hgF⟩,
    fun xuncW bnewW hBrPos hBrNeg hBrZero hbnewDef => ?_⟩
  have hcurv201 : pow2Z (-201) ≤ f64ValRat curvW := by
    have h2 : pow2Z (-200) = 2 * pow2Z (-201) := by rw [← pow2Z_add_one]; rfl
    grind
  have hdivFinOf : ∀ (numW : BitVec 64), f64IsFinite numW = true →
      (f64ValRat numW).abs ≤ pow2Z 638 → f64IsFinite (f64Div numW curvW) = true :=
    fun numW hnumF hnumAbs => by
      have ⟨_, hdNO⟩ := fdiv_nearestOrOverflow hnumF hcurvF (by grind)
      refine f64IsFinite_of_nearestOrOverflow_lt hdNO ?_
      have hqAbs : (f64ValRat numW / f64ValRat curvW).abs =
          (f64ValRat numW).abs / f64ValRat curvW := by
        have haA : (f64ValRat curvW).abs = f64ValRat curvW := by
          rw [rat_abs_eq]; simp [Rat.le_of_lt hcurvPos]
        have hm := rat_abs_mul (f64ValRat numW / f64ValRat curvW) (f64ValRat curvW)
        rw [haA, show f64ValRat numW / f64ValRat curvW * f64ValRat curvW = f64ValRat numW
          by grind] at hm
        have : f64ValRat curvW ≠ 0 := by grind
        grind
      rw [hqAbs]
      have hinv := rat_one_div_le_one_div (pow2Z_pos (-201)) hcurv201
      have hmul := rat_mul_le_mul (rat_abs_nonneg _)
        (rat_div_nonneg (by decide) hcurvPos) hnumAbs hinv
      have hdivEq : (f64ValRat numW).abs * (1 / f64ValRat curvW) =
          (f64ValRat numW).abs / f64ValRat curvW := by grind
      have hpowEq : pow2Z 638 * (1 / pow2Z (-201)) = pow2Z 839 := by
        have hp := pow2Z_add 839 (-201)
        have hne : pow2Z (-201) ≠ 0 := by have := pow2Z_pos (-201); grind
        grind
      rw [hdivEq, hpowEq] at hmul; exact pow2Z_le_lt_maxFinP hmul (by omega)
  have hxuncRes : f64IsFinite xuncW = true ∧
      (f64ValRat lpW < f64ValRat gW →
        f64IsFinite (f64Sub gW lpW) = true ∧ xuncW = f64Div (f64Sub gW lpW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
        f64IsFinite (f64Add gW lnW) = true ∧ xuncW = f64Div (f64Add gW lnW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
        f64ValRat xuncW = 0) := by
    by_cases h1 : f64ValRat lpW < f64ValRat gW
    · obtain ⟨numW, hnumRel, hdivRel⟩ := hBrPos h1
      have ⟨hnumNN, hnumNO⟩ := fsub_nearestOrOverflow hgF hlpF
      have hnumEq : numW = f64Sub gW lpW := floatResultRel_eq_pack_of_res_not_nan hnumRel hnumNN
      have hlpNN : 0 ≤ f64ValRat lpW := hlpV ▸ (R.hlamNN j).1
      have hnumExAbs : (f64ValRat gW - f64ValRat lpW).abs ≤ R.M_g + l0CardDeltaC R := by
        rw [rat_abs_eq (f64ValRat gW - f64ValRat lpW), ite_eq_left (by grind)]
        rw [rat_abs_le_iff] at hgAbsLe; grind
      have hnumF : f64IsFinite (f64Sub gW lpW) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hnumNO
          (pow2Z_le_lt_maxFinP (Rat.le_trans hnumExAbs hMgdc635) (by omega))
      have hnumRelErr := fsub_exact_subnormal_relErr hgF hlpF hnumF
      have hnumAbs636 : (f64ValRat (f64Sub gW lpW)).abs ≤ pow2Z 638 := by
        have ht := rat_abs_add_le (f64ValRat (f64Sub gW lpW) - (f64ValRat gW - f64ValRat lpW))
          (f64ValRat gW - f64ValRat lpW)
        rw [show f64ValRat (f64Sub gW lpW) - (f64ValRat gW - f64ValRat lpW) +
          (f64ValRat gW - f64ValRat lpW) = f64ValRat (f64Sub gW lpW) by grind] at ht
        have h1u : 1 + u64 ≤ 2 := by have := u64_le_half; grind
        have := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ 1 + u64) (rat_abs_nonneg _)
          h1u (Rat.le_trans hnumExAbs hMgdc635)
        have h638 : pow2Z 638 = 2 * pow2Z 637 := by rw [← pow2Z_add_one]; rfl
        grind
      have ⟨hdNN, _⟩ := fdiv_nearestOrOverflow hnumF hcurvF (by grind)
      rw [hnumEq] at hdivRel
      have hxEq : xuncW = f64Div (f64Sub gW lpW) curvW :=
        floatResultRel_eq_pack_of_res_not_nan hdivRel hdNN
      exact ⟨hxEq ▸ hdivFinOf _ hnumF hnumAbs636, fun _ => ⟨hnumF, hxEq⟩,
        fun h => absurd h1 h, fun h => absurd h1 h⟩
    · by_cases h2 : f64ValRat gW < -f64ValRat lnW
      · obtain ⟨numW, hnumRel, hdivRel⟩ := hBrNeg h1 h2
        have ⟨hnumNN, hnumNO⟩ := fadd_nearestOrOverflow hgF hlnF
        have hnumEq : numW = f64Add gW lnW := floatResultRel_eq_pack_of_res_not_nan hnumRel hnumNN
        have hlnNN : 0 ≤ f64ValRat lnW := hlnV ▸ (R.hlamNN j).2
        have hnumExAbs : (f64ValRat gW + f64ValRat lnW).abs ≤ R.M_g + l0CardDeltaC R := by
          rw [rat_abs_eq (f64ValRat gW + f64ValRat lnW),
            ite_eq_right (by grind : ¬(0 ≤ f64ValRat gW + f64ValRat lnW))]
          rw [rat_abs_le_iff] at hgAbsLe; grind
        have hnumF : f64IsFinite (f64Add gW lnW) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hnumNO
            (pow2Z_le_lt_maxFinP (Rat.le_trans hnumExAbs hMgdc635) (by omega))
        have hnumRelErr := fadd_exact_subnormal_relErr hgF hlnF hnumF
        have hnumAbs636 : (f64ValRat (f64Add gW lnW)).abs ≤ pow2Z 638 := by
          have ht := rat_abs_add_le (f64ValRat (f64Add gW lnW) - (f64ValRat gW + f64ValRat lnW))
            (f64ValRat gW + f64ValRat lnW)
          rw [show f64ValRat (f64Add gW lnW) - (f64ValRat gW + f64ValRat lnW) +
            (f64ValRat gW + f64ValRat lnW) = f64ValRat (f64Add gW lnW) by grind] at ht
          have h1u : 1 + u64 ≤ 2 := by have := u64_le_half; grind
          have := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ 1 + u64) (rat_abs_nonneg _)
            h1u (Rat.le_trans hnumExAbs hMgdc635)
          have h638 : pow2Z 638 = 2 * pow2Z 637 := by rw [← pow2Z_add_one]; rfl
          grind
        have ⟨hdNN, _⟩ := fdiv_nearestOrOverflow hnumF hcurvF (by grind)
        rw [hnumEq] at hdivRel
        have hxEq : xuncW = f64Div (f64Add gW lnW) curvW :=
          floatResultRel_eq_pack_of_res_not_nan hdivRel hdNN
        exact ⟨hxEq ▸ hdivFinOf _ hnumF hnumAbs636, fun h => absurd h h1,
          fun _ _ => ⟨hnumF, hxEq⟩, fun _ h => absurd h2 h⟩
      · rw [hBrZero h1 h2]
        exact ⟨f64IsFinite_zero, fun h => absurd h h1, fun _ h => absurd h h2,
          fun _ _ => f64ValRat_zero⟩
  have hxuncF := hxuncRes.1
  have hbnewF : f64IsFinite bnewW = true := by rw [hbnewDef]; split <;> split <;> assumption
  have hbnewVal : f64ValRat bnewW = ratClamp (f64ValRat loW) (f64ValRat hiW) (f64ValRat xuncW) := by
    rw [hbnewDef]; unfold ratClamp
    have hboxW : f64ValRat loW ≤ f64ValRat hiW := by rw [hloV, hhiV]; exact B.hbox j
    by_cases hlt : fcmpLeaf .lt .d xuncW loW = true
    · have hltR := (fcmpLeaf_eq_rat_lt hxuncF hloF).mp hlt
      have hngt : fcmpLeaf .gt .d loW hiW = false := by
        cases h : fcmpLeaf .gt .d loW hiW with
        | false => rfl
        | true => have := (fcmpLeaf_eq_rat_gt hloF hhiF).mp h; grind
      simp [hlt, hltR, hngt]
    · have hnltR : ¬(f64ValRat xuncW < f64ValRat loW) :=
        fun hc => hlt ((fcmpLeaf_eq_rat_lt hxuncF hloF).mpr hc)
      by_cases hgt : fcmpLeaf .gt .d xuncW hiW = true
      · have hgtR := (fcmpLeaf_eq_rat_gt hxuncF hhiF).mp hgt
        simp [hlt, hnltR, hgt, hgtR]
      · have hngtR : ¬(f64ValRat hiW < f64ValRat xuncW) :=
          fun hc => hgt ((fcmpLeaf_eq_rat_gt hxuncF hhiF).mpr hc)
        simp [hlt, hnltR, hgt, hngtR]
  have hProx := leaf_scalar_prox_err hgF hcurvF hlpF hlnF hloF hhiF
    (hlpV ▸ (R.hlamNN j).1) (hlnV ▸ (R.hlamNN j).2) (by rw [hloV, hhiV]; exact B.hbox j)
    hcurvPos (B.curv_pos j) hgErr hcurvErr hxuncF hxuncRes.2 hbnewVal
  have hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j := by
    rw [hloV, hhiV] at hProx; exact hProx.1
  have hbnewErr : (f64ValRat bnewW - B.coordTarget β j).abs ≤
      l0CardEpsCoordK n K R.M_X R.M_y R.M_β R.M_lam R.M_ρ cMin := by
    have h2 := hProx.2; rw [hloV, hhiV, hlpV, hlnV] at h2
    have htEq : ratClamp (B.lo j) (B.hi j)
        (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j) / B.curv j) =
        B.coordTarget β j := rfl
    rw [htEq] at h2
    have hsCLe : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs ≤ mgK + dCK :=
      Rat.le_trans (ratSoftAsym_abs_le_k (R.hlamNN j).1 (R.hlamNN j).2) hgAbsLe
    have hsExLe : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs ≤
        mgK := Rat.le_trans (ratSoftAsym_abs_le_k (R.hlamNN j).1 (R.hlamNN j).2) hgExAbs
    have hδcNN : 0 ≤ dCK := Rat.le_trans (rat_abs_nonneg _) hgErr
    have h2uNN : 0 ≤ (2 + u64) * u64 :=
      Rat.mul_nonneg (by have := u64_pos; grind) (Rat.le_of_lt u64_pos)
    have hinvC := rat_one_div_le_one_div (rat_div_pos hcPos (by decide : (0 : Rat) < 2)) hcurvLo
    have hnum1 : (2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
        dCK ≤ (2 + u64) * u64 * (mgK + dCK) + dCK := by
      have := Rat.mul_le_mul_of_nonneg_left hsCLe h2uNN; grind
    have ht1 : ((2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
        dCK) / f64ValRat curvW ≤ ((2 + u64) * u64 * (mgK + dCK) + dCK) / (cMin / 2) := by
      have hnn := Rat.mul_nonneg h2uNN
        (rat_abs_nonneg (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)))
      have hm := rat_mul_le_mul (by grind) (rat_div_nonneg (by decide) hcurvPos) hnum1 hinvC
      have he1 : ∀ a b : Rat, a * (1 / b) = a / b := fun _ _ => by grind
      rwa [he1, he1] at hm
    have hdenProd : (cMin / 2) * cMin ≤ f64ValRat curvW * B.curv j :=
      rat_mul_le_mul (rat_div_nonneg (Rat.le_of_lt hcPos) (by decide : (0 : Rat) < 2))
        (Rat.le_of_lt hcPos) hcurvLo hcurvLoJ
    have hinvCD := rat_one_div_le_one_div
      (rat_mul_pos (rat_div_pos hcPos (by decide : (0 : Rat) < 2)) hcPos) hdenProd
    have hnum2 := Rat.mul_le_mul_of_nonneg_right hsExLe R.δ_a_nonneg
    have ht2 : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs * R.δ_a /
        (f64ValRat curvW * B.curv j) ≤ mgK * R.δ_a / ((cMin / 2) * cMin) := by
      have hm := rat_mul_le_mul (Rat.mul_nonneg (rat_abs_nonneg _) R.δ_a_nonneg)
        (rat_div_nonneg (by decide) (rat_mul_pos hcurvPos (B.curv_pos j))) hnum2 hinvCD
      have he1 : ∀ a b : Rat, a * (1 / b) = a / b := fun _ _ => by grind
      rwa [he1, he1] at hm
    have hEqE : ((2 + u64) * u64 * (mgK + dCK) + dCK) / (cMin / 2) +
        mgK * R.δ_a / ((cMin / 2) * cMin) + eta64 =
        l0CardEpsCoordK n K R.M_X R.M_y R.M_β R.M_lam R.M_ρ cMin := by
      dsimp only [mgK, dCK, dDotK, dDriftK, MrK, dMaxK, MrHatK]
      unfold l0CardEpsCoordK l0LeafCMax BwenBoxRegime.δ_a BwenBoxRegime.δ_col
        BwenBoxRegime.δ_diag BwenBoxRegime.c_max
      rfl
    grind
  exact ⟨hxuncF, hbnewF, hbnewBox.1, hbnewBox.2, hbnewErr, fun deltaW hdeltaRel =>
    l0_card_k_delta_abs_bound R j hboldF hboldV hbnewF (R.boxFeas_abs_le hβBox j) hbnewBox
      hdeltaRel⟩

/-- **Support-`K` RN-Even Residual Update (`<= std3`):** Advances `l0CardDriftK K t` →
`l0CardDriftK K (t + 1)` at any active (`FIXED1`) coordinate (`t < K`). -/
theorem l0_card_k_res_add_step {n p K : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) {t : Nat} (ht : t < K)
    {β : RVec p} (j : Fin p) (i : Fin n) (hβBox : B.BoxFeas β) (_hSupp : supportCount β ≤ K)
    {boldW bnewW deltaW xW rW prodW rNewW : BitVec 64}
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hbnewF : f64IsFinite bnewW = true)
    (hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j)
    (hSupp' : supportCount (setCoord β j (f64ValRat bnewW)) ≤ K)
    (hdeltaRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW)
    (hdeltaF : f64IsFinite deltaW = true)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = B.X i j)
    (hrF : f64IsFinite rW = true)
    (hrDrift : (f64ValRat rW - B.res β i).abs ≤ l0CardDriftK K t R.M_y R.M_X R.M_β)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d deltaW) (unpackFloat .d xW)) prodW)
    (hrNewRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d rW) (unpackFloat .d prodW)) rNewW) :
    let β' := setCoord β j (f64ValRat bnewW)
    f64IsFinite prodW = true ∧ f64IsFinite rNewW = true ∧
    (f64ValRat rNewW - B.res β' i).abs ≤ l0CardDriftK K (t + 1) R.M_y R.M_X R.M_β := by
  intro β'
  let MrK := l0LeafMrK K R.M_y R.M_X R.M_β
  have hBds := l0_card_regime_pow2_bounds R hpM
  have hMrK_nn := l0LeafMrK_nonneg K R.hMy R.hMX R.hMβ
  have hMrK_le := l0LeafMrK_le_Mr R hKp
  have hMr415 : MrK ≤ pow2Z 415 := Rat.le_trans hMrK_le (l0_card_base_pow2_bounds R hpM).1
  have hβ'Box : B.BoxFeas β' := B.setCoord_boxFeas hβBox j hbnewBox
  have hβjAbs : (β j).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hbnewAbs : (f64ValRat bnewW).abs ≤ R.M_β := by
    have h1 := (rat_abs_le_iff.mp (R.hbox j).1).1; have h2 := (rat_abs_le_iff.mp (R.hbox j).2).2
    exact rat_abs_le_iff.mpr ⟨Rat.le_trans h1 hbnewBox.1, Rat.le_trans hbnewBox.2 h2⟩
  have hdiffAbs : (β j - f64ValRat bnewW).abs ≤ 2 * R.M_β := by
    have ht' := rat_abs_add_le (β j) (-f64ValRat bnewW)
    rw [rat_abs_neg, show β j + -f64ValRat bnewW = β j - f64ValRat bnewW by grind] at ht'; grind
  have ⟨hdNN, _⟩ := fsub_nearestOrOverflow hboldF hbnewF
  have hdEq : deltaW = f64Sub boldW bnewW := floatResultRel_eq_pack_of_res_not_nan hdeltaRel hdNN
  have hdRelErr := fsub_exact_subnormal_relErr hboldF hbnewF (hdEq ▸ hdeltaF)
  rw [← hdEq, hboldV] at hdRelErr
  have hdAbsLe : (f64ValRat deltaW).abs ≤ (1 + u64) * (2 * R.M_β) := by
    have ht' := rat_abs_add_le (f64ValRat deltaW - (β j - f64ValRat bnewW)) (β j - f64ValRat bnewW)
    rw [show f64ValRat deltaW - (β j - f64ValRat bnewW) + (β j - f64ValRat bnewW) =
      f64ValRat deltaW by grind] at ht'
    have hm := Rat.mul_le_mul_of_nonneg_left hdiffAbs (Rat.le_of_lt u64_pos); grind
  have hK1 : (1 : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (show 1 ≤ K by omega)
  have hMXβLe : R.M_X * R.M_β ≤ MrK := by
    dsimp only [MrK]; unfold l0LeafMrK
    have := Rat.mul_le_mul_of_nonneg_right hK1 (Rat.mul_nonneg R.hMX R.hMβ); have := R.hMy; grind
  have hdxAbs : (f64ValRat deltaW * f64ValRat xW).abs ≤ (1 + u64) * (2 * MrK) := by
    rw [rat_abs_mul, hxV]
    have h1 := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hdAbsLe (R.hX i j)
    have h2 := Rat.mul_le_mul_of_nonneg_left hMXβLe (by have := u64_pos; grind : 0 ≤ 2 * (1 + u64))
    grind
  have ⟨hpNN, hpNO⟩ := fmul_nearestOrOverflow hdeltaF hxF
  have hpEq : prodW = f64Mul deltaW xW := floatResultRel_eq_pack_of_res_not_nan hpRel hpNN
  have h1u2 : 1 + u64 ≤ 2 := by have := u64_le_half; grind
  have hpF : f64IsFinite prodW = true := by
    rw [hpEq]; refine f64IsFinite_of_nearestOrOverflow_lt hpNO ?_
    have h1 := Rat.mul_le_mul_of_nonneg_right h1u2 (by grind : 0 ≤ 2 * MrK)
    have h417 : 4 * pow2Z 415 = pow2Z 417 := by
      rw [show (417 : Int) = 416 + 1 by omega, pow2Z_add_one,
        show (416 : Int) = 415 + 1 by omega, pow2Z_add_one]; grind
    exact pow2Z_le_lt_maxFinP (by grind : (f64ValRat deltaW * f64ValRat xW).abs ≤ pow2Z 417)
      (by omega)
  have hpMix := fmul_mixedRnErr hdeltaF hxF (hpEq ▸ hpF)
  unfold MixedRnErr at hpMix; rw [← hpEq] at hpMix
  have hResUpdate : B.res β' i = B.res β i + (β j - f64ValRat bnewW) * B.X i j := by
    have hsub : B.matVec β' i - B.matVec β i = (f64ValRat bnewW - β j) * B.X i j := by
      unfold BwenProblem.matVec
      rw [← finSum_sub, finSum_congr (g := fun k => if k = j then (f64ValRat bnewW - β j) * B.X i j
        else 0) fun k => by
          dsimp only [β']; unfold setCoord; by_cases hkj : k = j
          · subst hkj; simp; grind
          · simp [hkj]; grind, finSum_ite_eq]
    unfold BwenProblem.res vecSub; grind
  have hpDiffErr : (f64ValRat prodW - (β j - f64ValRat bnewW) * B.X i j).abs ≤
      6 * u64 * MrK + eta64 := by
    have ht1 := rat_abs_add_le (f64ValRat prodW - f64ValRat deltaW * f64ValRat xW)
      (f64ValRat deltaW * f64ValRat xW - (β j - f64ValRat bnewW) * B.X i j)
    rw [show f64ValRat prodW - f64ValRat deltaW * f64ValRat xW +
      (f64ValRat deltaW * f64ValRat xW - (β j - f64ValRat bnewW) * B.X i j) =
      f64ValRat prodW - (β j - f64ValRat bnewW) * B.X i j by grind] at ht1
    have h2 : (f64ValRat deltaW * f64ValRat xW - (β j - f64ValRat bnewW) * B.X i j).abs ≤
        2 * u64 * MrK := by
      rw [hxV, show f64ValRat deltaW * B.X i j - (β j - f64ValRat bnewW) * B.X i j =
        (f64ValRat deltaW - (β j - f64ValRat bnewW)) * B.X i j by grind, rat_abs_mul]
      have hm1 := Rat.mul_le_mul_of_nonneg_left hdiffAbs (Rat.le_of_lt u64_pos)
      have hm2 := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _)
        (Rat.le_trans hdRelErr hm1) (R.hX i j)
      have hm3 := Rat.mul_le_mul_of_nonneg_left hMXβLe (by have := u64_pos; grind : 0 ≤ 2 * u64)
      grind
    have h3 := Rat.mul_le_mul_of_nonneg_left hdxAbs (Rat.le_of_lt u64_pos)
    have h4 := Rat.mul_le_mul_of_nonneg_right h1u2 (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
      (by grind : 0 ≤ 2 * MrK))
    grind
  have hmidErr : (f64ValRat rW + f64ValRat prodW - B.res β' i).abs ≤
      l0CardDriftK K t R.M_y R.M_X R.M_β + 6 * u64 * MrK + eta64 := by
    have ht1 := rat_abs_add_le (f64ValRat rW - B.res β i)
      (f64ValRat prodW - (β j - f64ValRat bnewW) * B.X i j)
    rw [show f64ValRat rW - B.res β i + (f64ValRat prodW - (β j - f64ValRat bnewW) * B.X i j) =
      f64ValRat rW + f64ValRat prodW - B.res β' i by rw [hResUpdate]; grind] at ht1
    grind
  have hmidAbs : (f64ValRat rW + f64ValRat prodW).abs ≤
      MrK + l0CardDriftK K t R.M_y R.M_X R.M_β + 6 * u64 * MrK + eta64 := by
    have ht1 := rat_abs_add_le (f64ValRat rW + f64ValRat prodW - B.res β' i) (B.res β' i)
    rw [show f64ValRat rW + f64ValRat prodW - B.res β' i + B.res β' i =
      f64ValRat rW + f64ValRat prodW by grind] at ht1
    have hres' := leaf_res_abs_le_MrK R hβ'Box hSupp' i; grind
  have ⟨hrNN, hrNO⟩ := fadd_nearestOrOverflow hrF hpF
  have hrEq : rNewW = f64Add rW prodW := floatResultRel_eq_pack_of_res_not_nan hrNewRel hrNN
  have hδtLe : l0CardDriftK K t R.M_y R.M_X R.M_β ≤ l0LeafDeltaRMaxK K R.M_y R.M_X R.M_β :=
    l0CardDriftK_le_max R.hMy R.hMX R.hMβ (by omega) (by omega)
  have hrNewF : f64IsFinite rNewW = true := by
    rw [hrEq]; refine f64IsFinite_of_nearestOrOverflow_lt hrNO ?_
    have hMrHat416 : l0CardMrHat R ≤ pow2Z 416 := hBds.2.2.1
    have h1 : MrK + l0CardDriftK K t R.M_y R.M_X R.M_β ≤ pow2Z 416 := by
      have hle := l0LeafMrHatK_le_card R hKp; unfold l0LeafMrHatK at hle; grind
    have h2 : 6 * u64 * MrK ≤ pow2Z 416 := by
      have hu6 : 6 * u64 ≤ 1 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
      have h6m : 6 * u64 * MrK ≤ MrK := by
        have := Rat.mul_le_mul_of_nonneg_right hu6 hMrK_nn; grind
      exact Rat.le_trans (Rat.le_trans h6m hMr415) (pow2Z_le_of_le (by omega))
    have h3 : eta64 ≤ pow2Z 416 := Rat.le_trans eta64_le_pow2Z (pow2Z_le_of_le (by omega))
    have h418 : 3 * pow2Z 416 ≤ pow2Z 418 := by
      have : pow2Z 418 = 4 * pow2Z 416 := by
        rw [show (418 : Int) = 417 + 1 by omega, pow2Z_add_one,
          show (417 : Int) = 416 + 1 by omega, pow2Z_add_one]; grind
      have := pow2Z_pos 416; grind
    have hmid418 : (f64ValRat rW + f64ValRat prodW).abs ≤ pow2Z 418 := by grind
    exact pow2Z_le_lt_maxFinP hmid418 (by omega)
  have hrRelErr := fadd_exact_subnormal_relErr hrF hpF (hrEq ▸ hrNewF)
  rw [← hrEq] at hrRelErr
  refine ⟨hpF, hrNewF, ?_⟩
  have htri := rat_abs_add_le (f64ValRat rNewW - (f64ValRat rW + f64ValRat prodW))
    (f64ValRat rW + f64ValRat prodW - B.res β' i)
  rw [show f64ValRat rNewW - (f64ValRat rW + f64ValRat prodW) +
    (f64ValRat rW + f64ValRat prodW - B.res β' i) = f64ValRat rNewW - B.res β' i by grind] at htri
  have hm := Rat.mul_le_mul_of_nonneg_left hmidAbs (Rat.le_of_lt u64_pos)
  have h6u : 6 * u64 * u64 * MrK ≤ u64 * MrK := by
    have h1 : 6 * u64 ≤ 1 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMrK_nn); grind
  have hue : u64 * eta64 ≤ eta64 := by
    have := Rat.mul_le_mul_of_nonneg_right (by have := u64_le_half; grind : u64 ≤ 1)
      (Rat.le_of_lt eta64_pos); grind
  have hstep : (1 + u64) * l0CardDriftK K t R.M_y R.M_X R.M_β + (8 * u64 * MrK + 2 * eta64) ≤
      l0CardDriftK K (t + 1) R.M_y R.M_X R.M_β := by
    unfold l0CardDriftK; rw [ratPow_succ, Rat.natCast_add]
    have hpow1 : 1 ≤ ratPow (1 + u64) (t + 1) := ratPow_ge_one_k (t + 1)
    have h1 := Rat.mul_le_mul_of_nonneg_right hpow1
      (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) hMrK_nn
          have := eta64_pos; grind : 0 ≤ 8 * u64 * MrK + 2 * eta64)
    rw [ratPow_succ] at h1; dsimp only [MrK] at h1 ⊢; grind
  grind

#assert_std3 l0CardDriftK_le_max
#assert_std3 leaf_res_abs_le_MrK
#assert_std3 card_penCoord_diff_le
#assert_std3 l0CardDualMvK_pow2_bounds
#assert_std3 l0CardEpsCoordK_nonneg
#assert_std3 leaf_obj_sub_of_supported
#assert_std3 l0_card_k_coord_curv_g_prox
#assert_std3 l0_card_k_res_add_step

end
end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath
