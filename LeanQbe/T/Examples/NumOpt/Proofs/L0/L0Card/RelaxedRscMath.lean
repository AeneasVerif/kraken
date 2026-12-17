/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedCoordMath
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.Examples.NumOpt.Spec.Convex.BwenDuality
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.RelaxedRscMath`: Pure-BSS (`ρ = 0`) RSC Leaf Convergence & Closure Math

Pure (`<= std3`, zero `sorry`, zero legacy tactics, zero C0 stepping) theory for **Pure BSS
(`∀ j, P.rho j = 0`)** complete leaves under `RestrictedStrongConvex P K μK`:
1. `l0_card_rsc_cycle_contraction`: composes `CR-1`'s `l0_rsc_ccd_cycle_contraction` (`q_rsc =
   rscCycleFactorQ K μK (n * M_X²)`, ZERO `1 / ρMin`, ZERO `βstar` existence!).
2. `l0_card_rsc_early_stop_subopt`: composes `CR-1`'s `l0_rsc_virtual_target_gap_le` +
   `rsc_corr_diff_sq_le` for the `max_delta < 1e-13` early-stop exit at `ρ = 0`.
3. `l0_rsc_dualGap_of_forall_subopt`: exact rational Frank-Wolfe primal-to-dual-gap bound
   (`B_a.obj β - B_a.dualObj (B_a.res β) ≤ (2 + 2 * D_S * F_S / η) * eps + η / 2`, ZERO `βstar`!).
4. `l0CardRscIterBound` (directly invoking `CR-1`'s logarithmic `rscLogIterBound`) and
   `l0_card_rsc_leaf_gap_closes` (composing `CR-1`'s `l0_rsc_ccd_log_iters_hit` +
   `bwen_leaf_dualObj_sub_le_of_res_err_K`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedRscMath

open LeanQbe.T Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath

@[expose] public section

/-! ## 1. Pure-BSS (`ρ = 0`) RSC Definitions (Floor, Contraction, & Logarithmic Sweep Bound) -/

/-- Support-`K` column-norm squared upper bound `L_max = n * M_X²`. -/
def l0CardRscLMax (n : Nat) (M_X : Rat) : Rat := (n : Rat) * ratSq M_X

/-- Support-`K` box-diameter squared bound `4 * K * M_β² ≥ B_a.boxDiamSq`. -/
def l0CardRscDMax (K : Nat) (M_β : Rat) : Rat := 4 * (K : Rat) * ratSq M_β

/-- Support-`K` Frobenius squared bound `n * K * M_X² ≥ F_S`. -/
def l0CardRscFMax (n K : Nat) (M_X : Rat) : Rat := (n : Rat) * (K : Rat) * ratSq M_X

/-- Per-cycle IEEE-754 rounding floor for Pure-BSS (`ρ = 0`) RSC CD (ZERO `p`, ZERO `ρMin`). -/
def l0CardRscECyc (n K : Nat) (M_X M_y M_β M_lam M_ρ μK : Rat) : Rat :=
  let εc := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ μK
  let cMax := l0LeafCMax n M_X M_ρ
  let L_max := l0CardRscLMax n M_X
  let MrK := l0LeafMrK K M_y M_X M_β
  let G1 := (n : Rat) * M_X * MrK + M_lam + M_ρ * M_β
  let eStep := (cMax / 2) * ratSq εc + G1 * εc
  let ePath := (K : Rat) * ((4 / μK) * eStep + 2 * ratSq εc)
  let eW := ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq M_X + M_ρ) / 2) * ratSq εc +
    (K : Rat) * G1 * εc
  (eW + ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (ePath + 4 * (K : Rat) * ratSq εc)) /
    (1 + rscCycleRatioC K μK L_max)

/-- Pure-BSS (`ρ = 0`) early-stop (`max_delta < 1e-13`) primal suboptimality bound (ZERO `p`). -/
def l0CardRscStopSubopt (n K : Nat) (M_X M_y M_β M_lam M_ρ μK : Rat) : Rat :=
  let εc := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ μK
  let L_max := l0CardRscLMax n M_X
  let MrK := l0LeafMrK K M_y M_X M_β
  let G1 := (n : Rat) * M_X * MrK + M_lam + M_ρ * M_β
  let eW := ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq M_X + M_ρ) / 2) * ratSq εc +
    (K : Rat) * G1 * εc
  eW + ((K : Rat) * (K : Rat) * ratSq L_max / μK) *
    ((K : Rat) * ratSq l0CardStopDeltaEff + 2 * (K : Rat) * ratSq εc)

/-- Combined non-decaying Pure-BSS primal floor (`E_cyc / (1 - q_rsc) + stopSubopt`). -/
def l0CardRscPrimalFloor (n K : Nat) (M_X M_y M_β M_lam M_ρ μK : Rat) : Rat :=
  l0CardRscECyc n K M_X M_y M_β M_lam M_ρ μK /
      (1 - rscCycleFactorQ K μK (l0CardRscLMax n M_X)) +
    l0CardRscStopSubopt n K M_X M_y M_β M_lam M_ρ μK

/-- Linear tolerance floor for Pure-BSS (`ρ = 0`) RSC leaf closure (`exactCard = false` is
100% `p`-FREE!). -/
def l0CardRscLinearFloor {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (μK M_lam0 : Rat) (exactCard : Bool) : Rat :=
  let pf := l0CardRscPrimalFloor n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
  let eFp := l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
    l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
    l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
    (if exactCard then l0CardNudgeErr Rg else 0)
  (1 + 4 * u64) * (2 * pf + eFp) + 4 * eta64

/-- Quadratic tolerance floor `Q` (`8 * Q < tol²`, i.e., `√(8 * Q) < tol`, ~`10⁻¹¹` in binary64)
for Pure-BSS (`ρ = 0`) RSC leaf closure (100% `p`-FREE!). -/
def l0CardRscQuadFloor {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (μK : Rat) : Rat :=
  let pf := l0CardRscPrimalFloor n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
  let DF := l0CardRscDMax K Rg.M_β * l0CardRscFMax n K Rg.M_X
  (1 + 4 * u64) * 16 * DF * pf

/-- Pure-BSS (`ρ = 0`) RSC tolerance condition: `0 < tol`, `8 * linearFloor < tol`,
`8 * quadFloor < tol²` (and `l0CardNudgeMinTol < tol` when `exactCard = true`). -/
def L0CardRscTolOk {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (μK M_lam0 tol : Rat) (exactCard : Bool) : Prop :=
  0 < tol ∧
  8 * l0CardRscLinearFloor Rg K μK M_lam0 exactCard < tol ∧
  8 * l0CardRscQuadFloor Rg K μK < ratSq tol ∧
  (exactCard = true → l0CardNudgeMinTol Rg < tol)

/-- **Logarithmic `O(c_rsc * log₂(H0 / tol))` Pure-BSS (`ρ = 0`) RSC Leaf Sweep Budget:**
Directly invokes `CR-1`'s `rscLogIterBound`! -/
def l0CardRscIterBound {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (μK tol : Rat) : Nat :=
  let L_max := l0CardRscLMax n Rg.M_X
  let DF := l0CardRscDMax K Rg.M_β * l0CardRscFMax n K Rg.M_X
  let epsTarget := (tol / 8) / ((1 + 4 * u64) * (2 + 16 * DF / tol))
  max 1 (rscLogIterBound K μK L_max (l0LeafH0K n Rg.M_y) epsTarget)

end

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private abbrev r_u : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
private abbrev r_e : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
private abbrev r_nn (n : Nat) : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
private abbrev r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private abbrev r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private abbrev r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private abbrev r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private abbrev r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private abbrev r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private abbrev r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
private theorem r_sub_tri (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b := Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nlt (a b : Nat) (h : Nat.ble (a + 1) b = true) :
    OfNat.ofNat (α := Rat) a < OfNat.ofNat b :=
  Rat.natCast_lt_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
private theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b :=
  rat_div_nonneg Rat.natCast_nonneg (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb))
private theorem r_qle (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)),
    show (c : Rat) / (d : Rat) * (b : Rat) = ((c : Rat) * (b : Rat)) / (d : Rat) by
      rw [Rat.div_def, Rat.div_def]; ac_rfl,
    rat_le_div_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hd)),
    ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
private theorem r_qeq_n (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)))]
private theorem r_qmul_n (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]; exact r_qeq_n (a * c) b d h
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b := by
  have h1 := Rat.add_lt_add_right (c := -b).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_abs_nn {x : Rat} (h : 0 ≤ x) : x.abs = x := by rw [rat_abs_eq, ite_eq_left h]
private theorem r_div2_eq (a : Rat) : a / 2 = (1 / 2) * a := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
private theorem r_inv_mul_pair {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := fun h0 => hb (by
    have h := congrArg (a⁻¹ * ·) h0
    rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ ha, Rat.one_mul, Rat.mul_zero] at h)
  have hm : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    rw [show a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) by ac_rfl,
      Rat.mul_inv_cancel _ ha, Rat.mul_inv_cancel _ hb, Rat.mul_one]
  have h := congrArg ((a * b)⁻¹ * ·) hm
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hab, Rat.one_mul, Rat.mul_one] at h; exact h.symm
private theorem r_one_sub_half : (1 : Rat) - 1 / 2 = 1 / 2 := by
  have h : (1 / 2 : Rat) + 1 / 2 = 1 := by
    rw [← Rat.mul_one (1 / 2 : Rat), ← Rat.mul_add, r_nadd 1 1 2 rfl, r_qmul_n 1 2 2 1 rfl]
  have h' := congrArg (· - 1 / 2) h.symm
  rwa [Rat.sub_eq_add_neg ((1 / 2 : Rat) + 1 / 2), Rat.add_assoc,
    Rat.add_neg_cancel, Rat.add_zero] at h'

public section

/-! ## 2. Pure-BSS (`ρ = 0`) RSC Cycle Contraction & Early-Stop Suboptimality -/

private theorem rsc_approxCycle_final_at_step {p : Nat} {steps pre suf : List (ApproxStep p)}
    {st : ApproxStep p} (β0 : RVec p)
    (hnodup : (steps.map ApproxStep.coord).Nodup)
    (hsp : steps = pre ++ st :: suf) (hacc : st.accepted = true) :
    approxCycle steps β0 st.coord = st.value := by
  have hnotS : st.coord ∉ suf.map ApproxStep.coord := by
    rw [hsp, List.map_append, List.map_cons] at hnodup
    exact (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  rw [hsp, approxCycle_append]
  have hstep : approxCycle (st :: suf) (approxCycle pre β0) =
      approxCycle suf (setCoord (approxCycle pre β0) st.coord st.value) := by
    dsimp only [approxCycle]; unfold applyApproxStep; rw [hacc]; simp only [↓reduceIte]
  rw [hstep, approxCycle_apply_of_not_mem hnotS]
  unfold setCoord; simp only [↓reduceIte]

private theorem rsc_filt_fixed1_le {p K : Nat} (a : Fin p → NodeState)
    (hcard : nodeFixed1Count a ≤ K) {steps : List (ApproxStep p)}
    (hcoords : steps.map ApproxStep.coord = List.finRange p) :
    (steps.filter (fun s => a s.coord == .fixed1)).length ≤ K := by
  have hmap : ∀ (l : List (ApproxStep p)),
      (l.filter (fun s => a s.coord == .fixed1)).length =
      ((l.map ApproxStep.coord).filter (fun j => a j == .fixed1)).length := by
    intro l; induction l with
    | nil => rfl
    | cons s tl ih =>
      simp only [List.filter_cons, List.map_cons]
      cases a s.coord == .fixed1 <;> simp [ih]
  rw [hmap steps, hcoords]
  have hfc : ((List.finRange p).filter (fun j => a j == .fixed1)).length =
      nodeFixed1Count a := by
    unfold nodeFixed1Count finCount
    have hgen : ∀ (l : List (Fin p)) (acc : Nat),
        l.foldl (fun c j => if (a j == .fixed1) = true then c + 1 else c) acc =
          acc + (l.filter (fun j => a j == .fixed1)).length := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc; simp only [List.foldl_cons, List.filter_cons]
        cases a x == .fixed1 with
        | true =>
          simp only [↓reduceIte, List.length_cons]
          rw [ih, Nat.add_assoc, Nat.add_comm 1]
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc
    simpa using (hgen (List.finRange p) 0).symm
  rw [hfc]; exact hcard

private theorem rsc_normSq_fin_sub_w {n p K : Nat} {P : L0BwenProb n p}
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {u w : RVec p} (hu : (leafBwenProb P a).BoxFeas u) (hw : (leafBwenProb P a).BoxFeas w)
    {εc : Rat} (hεcNN : 0 ≤ εc)
    (hsub : ∀ j : Fin p, a j = .fixed1 → (u j - w j).abs ≤ εc) :
    normSq (vecSub u w) ≤ (K : Rat) * ratSq εc := by
  unfold normSq vecSub
  have hs := finSum_le (f := fun j => ratSq (u j - w j))
    (g := fun j => if a j == .fixed1 then ratSq εc else 0) fun j => by
      cases ha : a j with
      | undec => exact absurd ha (hleaf j)
      | fixed0 =>
        have h1 := leafBoxFeas_supportedOn P a hleaf hu j (by unfold leafSupportMask; rw [ha]; rfl)
        have h2 := leafBoxFeas_supportedOn P a hleaf hw j (by unfold leafSupportMask; rw [ha]; rfl)
        rw [h1, h2]; unfold ratSq; simp only [Rat.sub_self, Rat.mul_zero, beq_iff_eq,
          reduceCtorEq, ↓reduceIte]; exact Rat.le_refl
      | fixed1 =>
        simp only [beq_self_eq_true, ↓reduceIte]
        exact rat_sq_le_sq_of_abs_le (a := u j - w j) (b := εc)
          (by rw [r_abs_nn hεcNN]; exact hsub j ha)
  rw [finSum_ite_bool_const] at hs
  exact r_tr hs (r_mr (Rat.natCast_le_natCast.mpr
    (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K)) (ratSq_nonneg εc))

private theorem rsc_step_obj_diff {n p K : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) (a : Fin p → NodeState)
    (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {βcur : RVec p} (j : Fin p) {val tVal εc : Rat} (hεcNN : 0 ≤ εc)
    (hnBox : (leafBwenProb P a).BoxFeas (setCoord βcur j val))
    (htBox : (leafBwenProb P a).BoxFeas (setCoord βcur j tVal))
    (herr : (val - tVal).abs ≤ εc) :
    let B_a := leafBwenProb P a
    let cMax := l0LeafCMax n Rg.M_X Rg.M_ρ
    let G1 := (n : Rat) * Rg.M_X * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + Rg.M_lam + Rg.M_ρ * Rg.M_β
    B_a.obj (setCoord βcur j val) - B_a.obj (setCoord βcur j tVal) ≤
      (cMax / 2) * ratSq εc + G1 * εc := by
  intro B_a cMax G1
  let βnxt := setCoord βcur j val; let βt := setCoord βcur j tVal
  let MrK := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  have hexp := B_a.obj_sub_expansion βnxt βt
  have hmv : normSq (vecSub (B_a.matVec βnxt) (B_a.matVec βt)) =
      B_a.colSq j * ratSq (val - tVal) := by
    have h1 : ∀ i : Fin n, B_a.matVec βnxt i - B_a.matVec βt i = B_a.X i j * (val - tVal) :=
      fun i => by
        unfold BwenProblem.matVec; rw [← finSum_sub]
        rw [finSum_congr (g := fun k => if k = j then B_a.X i j * (val - tVal) else 0) fun k => by
            dsimp only [βnxt, βt]; unfold setCoord
            by_cases h : k = j
            · subst h; simp only [↓reduceIte]; exact (r_mul_sub _ _ _).symm
            · simp only [h, ↓reduceIte, Rat.sub_self],
          finSum_ite_eq]
    unfold normSq vecSub BwenProblem.colSq BwenProblem.col
    have hcolEq : finSum (fun i : Fin n => ratSq (B_a.matVec βnxt i - B_a.matVec βt i)) =
        finSum (fun i : Fin n => ratSq (val - tVal) * ratSq (B_a.X i j)) :=
      finSum_congr fun i => by rw [h1 i]; unfold ratSq; ac_rfl
    rw [hcolEq, finSum_mul_left, Rat.mul_comm]; rfl
  have hcolLe : B_a.colSq j ≤ (n : Rat) * ratSq Rg.M_X := by
    unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := B_a.X i j) (b := Rg.M_X)
      (by rw [r_abs_nn Rg.hMX]; exact Rg.hX i j)
  have htSupp : supportCount βt ≤ K := by
    refine Nat.le_trans (finCount_le fun k hk => ?_) hcard
    cases hak : a k with
    | fixed1 => rfl
    | undec => exact absurd hak (hleaf k)
    | fixed0 =>
      have h0 := leafBoxFeas_supportedOn P a hleaf htBox k
        (by unfold leafSupportMask; rw [hak]; rfl)
      dsimp only [βt] at hk; simp [h0] at hk
  have hcorr : (B_a.corr βt j).abs ≤ (n : Rat) * Rg.M_X * MrK := by
    unfold BwenProblem.corr dot BwenProblem.col; refine r_tr (finSum_abs_le_l1 _) ?_
    unfold l1Norm; rw [Rat.mul_assoc (n : Rat), ← finSum_const (n := n)]
    exact finSum_le fun i => by
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i j)
        (leaf_res_abs_le_MrK (leafRegimeOf P Rg a) htBox htSupp i)
  have hpenSum : finSum (fun k => B_a.penCoord k (βnxt k) - B_a.penCoord k (βt k)) =
      B_a.penCoord j val - B_a.penCoord j tVal := by
    rw [finSum_congr (g := fun k => if k = j then B_a.penCoord j val - B_a.penCoord j tVal else 0)
      fun k => by
        dsimp only [βnxt, βt]; unfold setCoord
        by_cases h : k = j
        · subst h; simp only [↓reduceIte]
        · simp only [h, ↓reduceIte, Rat.sub_self], finSum_ite_eq]
  have hcorrSum : finSum (fun k => B_a.corr βt k * (βnxt k - βt k)) =
      B_a.corr βt j * (val - tVal) := by
    rw [finSum_congr (g := fun k => if k = j then B_a.corr βt j * (val - tVal) else 0) fun k => by
        dsimp only [βnxt, βt]; unfold setCoord
        by_cases h : k = j
        · subst h; simp only [↓reduceIte]
        · simp only [h, ↓reduceIte, Rat.sub_self, Rat.mul_zero], finSum_ite_eq]
  have hpenD := card_penCoord_diff_le B_a (leafRegimeOf P Rg a) j
    ((leafRegimeOf P Rg a).boxFeas_abs_le hnBox j)
    ((leafRegimeOf P Rg a).boxFeas_abs_le htBox j)
  dsimp only [leafRegimeOf, βnxt, βt] at hpenD; simp only [setCoord, ↓reduceIte] at hpenD
  have hsqE := rat_sq_le_sq_of_abs_le (a := val - tVal) (b := εc)
    (by rw [r_abs_nn hεcNN]; exact herr)
  have h1h := r_ml (rat_mul_le_mul (normSq_nonneg _) (ratSq_nonneg _) hcolLe hsqE) (r_qnn 1 2 rfl)
  have h2' := r_ml hsqE (rat_div_nonneg Rg.hMρ (r_nlt 0 2 rfl))
  have h3' := r_ml herr (r_an Rg.hMlam (r_mn Rg.hMρ Rg.hMβ))
  have h4' : -(B_a.corr βt j * (val - tVal)) ≤ (n : Rat) * Rg.M_X * MrK * εc := by
    have ha' := rat_neg_le_abs (B_a.corr βt j * (val - tVal)); rw [rat_abs_mul] at ha'
    exact r_tr ha' (rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hcorr herr)
  have hpen2 := r_tr hpenD (r_add h3' h2')
  rw [hmv, hpenSum, hcorrSum] at hexp
  have hcomb : (1 / 2) * (B_a.colSq j * ratSq (val - tVal)) - B_a.corr βt j * (val - tVal) +
      (B_a.penCoord j val - B_a.penCoord j tVal) ≤
      (1 / 2) * ((n : Rat) * ratSq Rg.M_X * ratSq εc) + (n : Rat) * Rg.M_X * MrK * εc +
      ((Rg.M_lam + Rg.M_ρ * Rg.M_β) * εc + (Rg.M_ρ / 2) * ratSq εc) := by
    rw [Rat.sub_eq_add_neg]; exact r_add (r_add h1h h4') hpen2
  rw [hexp]
  refine r_tr hcomb ?_
  dsimp only [cMax, G1]; unfold l0LeafCMax
  rw [r_div2_eq ((n : Rat) * ratSq Rg.M_X + Rg.M_ρ), r_div2_eq Rg.M_ρ,
    Rat.mul_add (1 / 2), Rat.add_mul ((1 / 2) * _),
    Rat.add_mul ((n : Rat) * Rg.M_X * MrK + Rg.M_lam), Rat.add_mul ((n : Rat) * Rg.M_X * MrK),
    Rat.add_mul Rg.M_lam]
  rw [show (1 / 2) * ((n : Rat) * ratSq Rg.M_X * ratSq εc) + (n : Rat) * Rg.M_X * MrK * εc +
      (Rg.M_lam * εc + Rg.M_ρ * Rg.M_β * εc + (1 / 2) * Rg.M_ρ * ratSq εc) =
      (1 / 2) * ((n : Rat) * ratSq Rg.M_X) * ratSq εc + (1 / 2) * Rg.M_ρ * ratSq εc +
      ((n : Rat) * Rg.M_X * MrK * εc + Rg.M_lam * εc + Rg.M_ρ * Rg.M_β * εc) by ac_rfl]
  exact Rat.le_refl

private theorem rsc_one_add_ratioC_pos (K : Nat) {μK L_max : Rat} (hμPos : 0 < μK) :
    0 < 1 + rscCycleRatioC K μK L_max := by
  unfold rscCycleRatioC
  have hden : 0 < ratSq μK := rat_mul_pos hμPos hμPos
  have hnn := rat_div_nonneg
    (r_mn (r_mn (r_mn (r_nle 0 4 rfl) (r_nn K)) (r_nn K)) (ratSq_nonneg L_max)) hden
  exact rat_lt_of_lt_of_le (r_nlt 0 1 rfl) (r_le_add_r hnn)

private theorem rsc_ecyc_nonneg (n K : Nat) {M_X M_y M_β M_lam M_ρ μK : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hμPos : 0 < μK) :
    0 ≤ l0CardRscECyc n K M_X M_y M_β M_lam M_ρ μK := by
  unfold l0CardRscECyc l0LeafCMax l0CardRscLMax
  let εc := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ μK
  have hε : 0 ≤ εc := l0CardEpsCoordK_nonneg (n := n) (K := K) (M_lam := M_lam)
    hMX hMy hMβ hMρ hμPos
  have hmr := l0LeafMrK_nonneg K hMy hMX hMβ
  have hcMax := r_an (r_mn (r_nn n) (ratSq_nonneg M_X)) hMρ
  have hG1 := r_an (r_an (r_mn (r_mn (r_nn n) hMX) hmr) hMlam) (r_mn hMρ hMβ)
  have heStep := r_an (r_mn (rat_div_nonneg hcMax (r_nlt 0 2 rfl)) (ratSq_nonneg εc)) (r_mn hG1 hε)
  have hePath := r_mn (r_nn K)
    (r_an (r_mn (rat_div_nonneg (r_nle 0 4 rfl) hμPos) heStep)
      (r_mn (r_nle 0 2 rfl) (ratSq_nonneg εc)))
  have hkn := r_an (r_mn (r_mn (r_nn n) (r_nn K)) (ratSq_nonneg M_X)) hMρ
  have heW := r_an (r_mn (rat_div_nonneg (r_mn (r_nn K) hkn) (r_nlt 0 2 rfl)) (ratSq_nonneg εc))
    (r_mn (r_mn (r_nn K) hG1) hε)
  have hK2L := rat_div_nonneg
    (r_mn (r_mn (r_nn K) (r_nn K)) (ratSq_nonneg ((n : Rat) * ratSq M_X))) hμPos
  have h4k := r_mn (r_mn (r_nle 0 4 rfl) (r_nn K)) (ratSq_nonneg εc)
  exact rat_div_nonneg (r_an heW (r_mn hK2L (r_an hePath h4k)))
    (rsc_one_add_ratioC_pos K (L_max := (n : Rat) * ratSq M_X) hμPos)

private theorem rsc_stopSubopt_nonneg (n K : Nat) {M_X M_y M_β M_lam M_ρ μK : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hμPos : 0 < μK) :
    0 ≤ l0CardRscStopSubopt n K M_X M_y M_β M_lam M_ρ μK := by
  unfold l0CardRscStopSubopt l0CardRscLMax
  let εc := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ μK
  have hε : 0 ≤ εc := l0CardEpsCoordK_nonneg (n := n) (K := K) (M_lam := M_lam)
    hMX hMy hMβ hMρ hμPos
  have hmr := l0LeafMrK_nonneg K hMy hMX hMβ
  have hG1 := r_an (r_an (r_mn (r_mn (r_nn n) hMX) hmr) hMlam) (r_mn hMρ hMβ)
  have hkn := r_an (r_mn (r_mn (r_nn n) (r_nn K)) (ratSq_nonneg M_X)) hMρ
  have heW := r_an (r_mn (rat_div_nonneg (r_mn (r_nn K) hkn) (r_nlt 0 2 rfl)) (ratSq_nonneg εc))
    (r_mn (r_mn (r_nn K) hG1) hε)
  have hK2L := rat_div_nonneg
    (r_mn (r_mn (r_nn K) (r_nn K)) (ratSq_nonneg ((n : Rat) * ratSq M_X))) hμPos
  have hkd := r_mn (r_nn K) (ratSq_nonneg l0CardStopDeltaEff)
  have h2k := r_mn (r_mn (r_nle 0 2 rfl) (r_nn K)) (ratSq_nonneg εc)
  exact r_an heW (r_mn hK2L (r_an hkd h2k))

/-- **Pure-BSS (`ρ = 0`) RSC Cycle Contraction (`<= std3`):** Composes `CR-1`'s
`l0_rsc_ccd_cycle_contraction` directly — works even when `∀ j, P.rho j = 0`, ZERO `βstar`! -/
theorem l0_card_rsc_cycle_contraction {n p K : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) {μK : Rat} (hrsc : RestrictedStrongConvex P K μK)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {β0 : RVec p} {steps : List (ApproxStep p)}
    (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    (hβ0 : (leafBwenProb P a).BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, (leafBwenProb P a).lo st.coord ≤ st.value ∧
      st.value ≤ (leafBwenProb P a).hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - (leafBwenProb P a).coordTarget (approxCycle pre β0) st.coord).abs ≤
        l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK) :
    let B_a := leafBwenProb P a
    let q := rscCycleFactorQ K μK (l0CardRscLMax n Rg.M_X)
    B_a.BoxFeas (approxCycle steps β0) ∧
    ∀ γ : RVec p, B_a.BoxFeas γ →
      B_a.obj (approxCycle steps β0) - B_a.obj γ ≤
        q * (B_a.obj β0 - B_a.obj γ) +
          l0CardRscECyc n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK := by
  intro B_a q
  have hμPos : 0 < μK := hrsc.1
  let εc := l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
  have hεcNN : 0 ≤ εc := l0CardEpsCoordK_nonneg Rg.hMX Rg.hMy Rg.hMβ Rg.hMρ hμPos
  have hfinBox := leaf_approxCycle_boxFeas steps hβ0 (fun s hs _ => hstepBox s hs)
  refine ⟨hfinBox, fun γ hγ => ?_⟩
  have hnodup : (steps.map ApproxStep.coord).Nodup := by rw [hcoords]; exact List.nodup_finRange p
  have hcov : ∀ j : Fin p, ∃ pre st suf, steps = pre ++ st :: suf ∧ st.coord = j := fun j => by
    have hmem : j ∈ steps.map ApproxStep.coord := by rw [hcoords]; exact List.mem_finRange j
    obtain ⟨st, hstMem, hstEq⟩ := List.mem_map.mp hmem
    obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hstMem
    exact ⟨pre, st, suf, hsp, hstEq⟩
  let before : Fin p → RVec p := fun j => approxCycle (Classical.choose (hcov j)) β0
  let w : RVec p := fun j => B_a.coordTarget (before j) j
  have hwBox : B_a.BoxFeas w := fun j => B_a.coordTarget_boxFeas (before j) j
  have hBeforeSpec : ∀ j : Fin p, ∃ pre st suf, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0 := fun j => by
    let pre := Classical.choose (hcov j)
    obtain ⟨st, suf, hsp, hcj⟩ := Classical.choose_spec (hcov j)
    exact ⟨pre, st, suf, hsp, hcj, rfl⟩
  have hfinSubW : ∀ j : Fin p, a j = .fixed1 → (approxCycle steps β0 j - w j).abs ≤ εc :=
    fun j _ => by
    obtain ⟨pre, st, suf, hsp, hcj, hbj⟩ := hBeforeSpec j
    have hval := rsc_approxCycle_final_at_step β0 hnodup hsp (hacc st (by rw [hsp]; simp))
    rw [hcj] at hval
    have herr := hstepErr pre st suf hsp; rw [hcj, ← hbj, ← hval] at herr; exact herr
  have hEw := leaf_obj_sub_of_supported Rg a hleaf hcard hfinBox hwBox hεcNN hfinSubW
  have hΔ2 := rsc_normSq_fin_sub_w a hleaf hcard hfinBox hwBox hεcNN hfinSubW
  let cMax := l0LeafCMax n Rg.M_X Rg.M_ρ
  let MrK := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let G1 := (n : Rat) * Rg.M_X * MrK + Rg.M_lam + Rg.M_ρ * Rg.M_β
  let eStep := (cMax / 2) * ratSq εc + G1 * εc
  let ePath := (K : Rat) * ((4 / μK) * eStep + 2 * ratSq εc)
  have hPath : actualStepSq steps β0 ≤ (4 / μK) * (B_a.obj β0 - B_a.obj (approxCycle steps β0)) +
      ePath := by
    have hstepBound : ∀ (pre : List (ApproxStep p)) (st : ApproxStep p) (suf : List (ApproxStep p)),
        steps = pre ++ st :: suf →
        let βcur := approxCycle pre β0
        let βnxt := setCoord βcur st.coord st.value
        ratSq (st.value - βcur st.coord) ≤
          (4 / μK) * (B_a.obj βcur - B_a.obj βnxt) +
            (if a st.coord == .fixed1 then (4 / μK) * eStep + 2 * ratSq εc else 0) := by
      intro pre st suf hsp βcur βnxt
      have hcurBox : B_a.BoxFeas βcur := leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ =>
        hstepBox s (by rw [hsp]; exact List.mem_append_left _ hs))
      cases ha : a st.coord with
      | undec => exact absurd ha (hleaf st.coord)
      | fixed0 =>
        have h0c := leafBoxFeas_supportedOn P a hleaf hcurBox st.coord
          (by unfold leafSupportMask; rw [ha]; rfl)
        have hboxS := hstepBox st (by rw [hsp]; simp)
        dsimp only [B_a, leafBwenProb] at hboxS; simp only [ha, ↓reduceIte] at hboxS
        have hv0 : st.value = 0 := Rat.le_antisymm hboxS.2 hboxS.1
        have hbnxtEq : βnxt = βcur := funext fun k => by
          dsimp only [βnxt]; unfold setCoord; by_cases hkc : k = st.coord
          · subst hkc; simp [hv0, h0c]
          · simp [hkc]
        rw [hv0, h0c, hbnxtEq]; unfold ratSq; simp only [Rat.sub_self, Rat.mul_zero, beq_iff_eq,
          reduceCtorEq, ↓reduceIte, Rat.add_zero]; exact Rat.le_refl
      | fixed1 =>
        simp only [beq_self_eq_true, ↓reduceIte]
        let tVal := B_a.coordTarget βcur st.coord
        let βt := setCoord βcur st.coord tVal
        have htBox : B_a.BoxFeas βt :=
          B_a.setCoord_boxFeas hcurBox st.coord (B_a.coordTarget_boxFeas βcur st.coord)
        have hnBox : B_a.BoxFeas βnxt :=
          B_a.setCoord_boxFeas hcurBox st.coord (hstepBox st (by rw [hsp]; simp))
        have herr := hstepErr pre st suf hsp
        have hgain := B_a.coordGain_ge_half_quad hcurBox st.coord
        have hcurvGe : μK ≤ B_a.curv st.coord :=
          (rsc_colSq_ge_mu hrsc (S := leafSupportMask a) hcard
            (by unfold leafSupportMask; rw [ha]; rfl)).2
        have hq1 : (μK / 2) * ratSq (tVal - βcur st.coord) ≤ B_a.obj βcur - B_a.obj βt :=
          r_tr (r_mr (rat_div_le_div_of_nonneg_right hcurvGe (r_nlt 0 2 rfl))
            (ratSq_nonneg (tVal - βcur st.coord))) hgain
        have hdiffObj : B_a.obj βnxt - B_a.obj βt ≤ eStep :=
          rsc_step_obj_diff Rg a hleaf hcard st.coord hεcNN hnBox htBox herr
        have htri := rat_sq_add_le_two_mul (st.value - tVal) (tVal - βcur st.coord)
        rw [r_sub_tri] at htri
        have hsqE := rat_sq_le_sq_of_abs_le (a := st.value - tVal) (b := εc)
          (by rw [r_abs_nn hεcNN]; exact herr)
        have hsum1 : (μK / 2) * ratSq (tVal - βcur st.coord) ≤
            (B_a.obj βcur - B_a.obj βnxt) + eStep := by
          have hstep : B_a.obj βcur - B_a.obj βt ≤ (B_a.obj βcur - B_a.obj βnxt) + eStep := by
            have h1 := r_add (Rat.le_refl (a := B_a.obj βcur - B_a.obj βnxt)) hdiffObj
            rwa [r_sub_tri] at h1
          exact r_tr hq1 hstep
        have hmul4 := r_ml hsum1 (rat_div_nonneg (r_nle 0 4 rfl) hμPos)
        have hne : μK ≠ 0 := Rat.ne_of_gt hμPos
        have h4eq : (4 / μK) * ((μK / 2) * ratSq (tVal - βcur st.coord)) =
            2 * ratSq (tVal - βcur st.coord) := by
          rw [Rat.div_def, Rat.div_def,
            show 4 * μK⁻¹ * (μK * 2⁻¹ * ratSq (tVal - βcur st.coord)) =
              ((4 : Rat) * 2⁻¹) * (μK⁻¹ * μK) * ratSq (tVal - βcur st.coord) by ac_rfl,
            ← Rat.div_def 4 2, r_qeq_n 4 2 2 rfl, Rat.inv_mul_cancel _ hne, Rat.mul_one]
        rw [h4eq, Rat.mul_add (4 / μK)] at hmul4
        refine r_tr htri (r_tr (r_add (r_ml hsqE (r_nle 0 2 rfl)) hmul4) ?_)
        rw [show 2 * ratSq εc + ((4 / μK) * (B_a.obj βcur - B_a.obj βnxt) + (4 / μK) * eStep) =
          (4 / μK) * (B_a.obj βcur - B_a.obj βnxt) + ((4 / μK) * eStep + 2 * ratSq εc) by ac_rfl]
        exact Rat.le_refl
    have htele : ∀ (xs : List (ApproxStep p)) (pre0 : List (ApproxStep p)),
        steps = pre0 ++ xs →
        actualStepSq xs (approxCycle pre0 β0) ≤
          (4 / μK) * (B_a.obj (approxCycle pre0 β0) -
            B_a.obj (approxCycle xs (approxCycle pre0 β0))) +
          ((xs.filter (fun s => a s.coord == .fixed1)).length : Rat) *
            ((4 / μK) * eStep + 2 * ratSq εc) := by
      intro xs; induction xs with
      | nil =>
        intro pre0 _; simp only [actualStepSq, approxCycle, List.filter_nil, List.length_nil,
          Rat.sub_self, Rat.mul_zero, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul,
          Rat.add_zero]
        exact Rat.le_refl
      | cons st tl ih =>
        intro pre0 hsp
        have hstAcc : st.accepted = true := hacc st (by rw [hsp]; simp)
        have h1 := hstepBound pre0 st tl hsp; dsimp only at h1
        have hih := ih (pre0 ++ [st]) (by rw [hsp]; simp)
        have hcyc : approxCycle (pre0 ++ [st]) β0 =
          setCoord (approxCycle pre0 β0) st.coord st.value := by
          rw [approxCycle_append]; dsimp only [approxCycle]; unfold applyApproxStep; rw [hstAcc]
          simp only [↓reduceIte]
        rw [hcyc] at hih
        have hactCons : actualStepSq (st :: tl) (approxCycle pre0 β0) =
            ratSq (st.value - approxCycle pre0 β0 st.coord) +
              actualStepSq tl (setCoord (approxCycle pre0 β0) st.coord st.value) := by
          dsimp only [actualStepSq]; unfold applyApproxStep; rw [hstAcc]
          simp only [↓reduceIte, setCoord]
        have hcycCons : approxCycle (st :: tl) (approxCycle pre0 β0) =
            approxCycle tl (setCoord (approxCycle pre0 β0) st.coord st.value) := by
          dsimp only [approxCycle]; unfold applyApproxStep; rw [hstAcc]; simp only [↓reduceIte]
        rw [hactCons, hcycCons, List.filter_cons]
        have hcomb := r_add h1 hih
        rw [show (4 / μK) * (B_a.obj (approxCycle pre0 β0) -
              B_a.obj (setCoord (approxCycle pre0 β0) st.coord st.value)) +
            (if a st.coord == .fixed1 then (4 / μK) * eStep + 2 * ratSq εc else 0) +
            ((4 / μK) * (B_a.obj (setCoord (approxCycle pre0 β0) st.coord st.value) -
              B_a.obj (approxCycle tl (setCoord (approxCycle pre0 β0) st.coord st.value))) +
              ((tl.filter (fun s => a s.coord == .fixed1)).length : Rat) *
                ((4 / μK) * eStep + 2 * ratSq εc)) =
            ((4 / μK) * (B_a.obj (approxCycle pre0 β0) -
              B_a.obj (setCoord (approxCycle pre0 β0) st.coord st.value)) +
              (4 / μK) * (B_a.obj (setCoord (approxCycle pre0 β0) st.coord st.value) -
                B_a.obj (approxCycle tl (setCoord (approxCycle pre0 β0) st.coord st.value)))) +
            ((if a st.coord == .fixed1 then (4 / μK) * eStep + 2 * ratSq εc else 0) +
              ((tl.filter (fun s => a s.coord == .fixed1)).length : Rat) *
                ((4 / μK) * eStep + 2 * ratSq εc)) by ac_rfl,
          ← Rat.mul_add (4 / μK), r_sub_tri] at hcomb
        cases hfi : a st.coord == .fixed1
        · simp only [hfi, Bool.false_eq_true, ↓reduceIte, Rat.zero_add] at hcomb ⊢; exact hcomb
        · simp only [hfi, ↓reduceIte, List.length_cons, Rat.natCast_add] at hcomb ⊢
          rw [show ((4 / μK) * eStep + 2 * ratSq εc) +
              ((tl.filter (fun s => a s.coord == .fixed1)).length : Rat) *
                ((4 / μK) * eStep + 2 * ratSq εc) =
              (((tl.filter (fun s => a s.coord == .fixed1)).length : Rat) + ((1 : Nat) : Rat)) *
                ((4 / μK) * eStep + 2 * ratSq εc) by
            rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul, Rat.add_comm]]
            at hcomb
          exact hcomb
    have hfull := htele steps [] (by simp); simp only [approxCycle] at hfull
    have hfiltLe := rsc_filt_fixed1_le a hcard hcoords
    have hstepNN : 0 ≤ (4 / μK) * eStep + 2 * ratSq εc := by
      have hcNN : 0 ≤ cMax := r_an (r_mn (r_nn n) (ratSq_nonneg Rg.M_X)) Rg.hMρ
      have hgNN : 0 ≤ G1 :=
        r_an (r_an (r_mn (r_mn (r_nn n) Rg.hMX) (l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ))
          Rg.hMlam) (r_mn Rg.hMρ Rg.hMβ)
      have heNN : 0 ≤ eStep :=
        r_an (r_mn (rat_div_nonneg hcNN (r_nlt 0 2 rfl)) (ratSq_nonneg εc)) (r_mn hgNN hεcNN)
      exact r_an (r_mn (rat_div_nonneg (r_nle 0 4 rfl) hμPos) heNN)
        (r_mn (r_nle 0 2 rfl) (ratSq_nonneg εc))
    exact r_tr hfull (r_al (r_mr (Rat.natCast_le_natCast.mpr hfiltLe) hstepNN))
  -- Compose `CR-1`'s `l0_rsc_ccd_cycle_contraction` directly!
  have hLnn : 0 ≤ l0CardRscLMax n Rg.M_X := r_mn (r_nn n) (ratSq_nonneg Rg.M_X)
  have hLbd : ∀ j : Fin p, leafSupportMask a j = true → P.colSq j ≤ l0CardRscLMax n Rg.M_X := by
    intro j _; unfold l0CardRscLMax BwenProblem.colSq normSq BwenProblem.col
    rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := P.X i j) (b := Rg.M_X)
      (by rw [r_abs_nn Rg.hMX]; exact Rg.hX i j)
  have hbeforeS : ∀ j : Fin p, leafSupportMask a j = true →
    SupportedOn (leafSupportMask a) (before j) := by
    intro j _
    obtain ⟨pre, st, suf, hsp, _, hbj⟩ := hBeforeSpec j
    rw [hbj]
    exact leafBoxFeas_supportedOn P a hleaf (leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ =>
      hstepBox s (by rw [hsp]; exact List.mem_append_left _ hs)))
  have hRaw := l0_rsc_ccd_cycle_contraction P hrsc hLnn a hleaf hcard hLbd hnodup hγ before
    hbeforeS (fun j _ => by
      obtain ⟨pre, st, suf, hsp, hcj, hbj⟩ := hBeforeSpec j; exact ⟨pre, suf, st, hsp, hcj, hbj⟩)
    hEw hPath
  have hΔ2Le : ((K : Rat) * (K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) / μK) *
      (ePath + 4 * normSq (vecSub (approxCycle steps β0) w)) ≤
      ((K : Rat) * (K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) / μK) *
        (ePath + 4 * ((K : Rat) * ratSq εc)) :=
    r_ml (r_al (r_ml hΔ2 (r_nle 0 4 rfl)))
      (rat_div_nonneg (r_mn (r_mn (r_nn K) (r_nn K)) (ratSq_nonneg _)) hμPos)
  have hdiv := rat_div_le_div_of_nonneg_right
    (r_al (c := ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ) / 2) * ratSq εc +
      (K : Rat) * G1 * εc) hΔ2Le)
    (rsc_one_add_ratioC_pos K (L_max := l0CardRscLMax n Rg.M_X) hμPos)
  unfold l0CardRscECyc; dsimp only [B_a, q, ePath, eStep, cMax, G1, MrK, εc] at hRaw hdiv ⊢
  rw [show 4 * ((K : Rat) * ratSq εc) = 4 * (K : Rat) * ratSq εc by ac_rfl] at hdiv
  exact r_tr hRaw (r_al hdiv)

/-- **Pure-BSS (`ρ = 0`) RSC Early-Stop (`max_delta < 1e-13`) Primal Suboptimality (`<= std3`):** -/
theorem l0_card_rsc_early_stop_subopt {n p K : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) {μK : Rat} (hrsc : RestrictedStrongConvex P K μK)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {β0 : RVec p} {steps : List (ApproxStep p)}
    (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    (hβ0 : (leafBwenProb P a).BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, (leafBwenProb P a).lo st.coord ≤ st.value ∧
      st.value ≤ (leafBwenProb P a).hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - (leafBwenProb P a).coordTarget (approxCycle pre β0) st.coord).abs ≤
        l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK)
    (hstepMove : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - approxCycle pre β0 st.coord).abs ≤ l0CardStopDeltaEff) :
    let B_a := leafBwenProb P a
    ∀ γ : RVec p, B_a.BoxFeas γ →
      B_a.obj (approxCycle steps β0) - B_a.obj γ ≤
        l0CardRscStopSubopt n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK := by
  intro B_a γ hγ
  have hμPos : 0 < μK := hrsc.1
  let εc := l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
  have hεcNN : 0 ≤ εc := l0CardEpsCoordK_nonneg Rg.hMX Rg.hMy Rg.hMβ Rg.hMρ hμPos
  have hδNN : (0 : Rat) ≤ l0CardStopDeltaEff := r_qnn 2 10000000000000 rfl
  have hfinBox := leaf_approxCycle_boxFeas steps hβ0 (fun s hs _ => hstepBox s hs)
  have hnodup : (steps.map ApproxStep.coord).Nodup := by rw [hcoords]; exact List.nodup_finRange p
  have hcov : ∀ j : Fin p, ∃ pre st suf, steps = pre ++ st :: suf ∧ st.coord = j := fun j => by
    have hmem : j ∈ steps.map ApproxStep.coord := by rw [hcoords]; exact List.mem_finRange j
    obtain ⟨st, hstMem, hstEq⟩ := List.mem_map.mp hmem
    obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hstMem
    exact ⟨pre, st, suf, hsp, hstEq⟩
  let before : Fin p → RVec p := fun j => approxCycle (Classical.choose (hcov j)) β0
  let w : RVec p := fun j => B_a.coordTarget (before j) j
  have hwBox : B_a.BoxFeas w := fun j => B_a.coordTarget_boxFeas (before j) j
  have hBeforeSpec : ∀ j : Fin p, ∃ pre st suf, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0 := fun j => by
    let pre := Classical.choose (hcov j)
    obtain ⟨st, suf, hsp, hcj⟩ := Classical.choose_spec (hcov j)
    exact ⟨pre, st, suf, hsp, hcj, rfl⟩
  have hfinSubW : ∀ j : Fin p, a j = .fixed1 → (approxCycle steps β0 j - w j).abs ≤ εc :=
    fun j _ => by
    obtain ⟨pre, st, suf, hsp, hcj, hbj⟩ := hBeforeSpec j
    have hval := rsc_approxCycle_final_at_step β0 hnodup hsp (hacc st (by rw [hsp]; simp))
    rw [hcj] at hval
    have herr := hstepErr pre st suf hsp; rw [hcj, ← hbj, ← hval] at herr; exact herr
  have hEw := leaf_obj_sub_of_supported Rg a hleaf hcard hfinBox hwBox hεcNN hfinSubW
  have hΔ2 := rsc_normSq_fin_sub_w a hleaf hcard hfinBox hwBox hεcNN hfinSubW
  have hActSq : actualStepSq steps β0 ≤ (K : Rat) * ratSq l0CardStopDeltaEff := by
    have htele : ∀ (xs pre0 : List (ApproxStep p)), steps = pre0 ++ xs →
        actualStepSq xs (approxCycle pre0 β0) ≤
          ((xs.filter (fun s => a s.coord == .fixed1)).length : Rat) * ratSq l0CardStopDeltaEff :=
            by
      intro xs; induction xs with
      | nil => intro _ _; simp [actualStepSq]
      | cons st tl ih =>
        intro pre0 hsp
        have hstAcc := hacc st (by rw [hsp]; simp)
        have hih := ih (pre0 ++ [st]) (by rw [hsp]; simp)
        have hcyc : approxCycle (pre0 ++ [st]) β0 =
          setCoord (approxCycle pre0 β0) st.coord st.value := by
          rw [approxCycle_append]; dsimp only [approxCycle]; unfold applyApproxStep; rw [hstAcc]
          simp only [↓reduceIte]
        rw [hcyc] at hih
        have hactCons : actualStepSq (st :: tl) (approxCycle pre0 β0) =
            ratSq (st.value - approxCycle pre0 β0 st.coord) +
              actualStepSq tl (setCoord (approxCycle pre0 β0) st.coord st.value) := by
          dsimp only [actualStepSq]; unfold applyApproxStep; rw [hstAcc]
          simp only [↓reduceIte, setCoord]
        rw [hactCons, List.filter_cons]
        cases ha : a st.coord with
        | undec => exact absurd ha (hleaf st.coord)
        | fixed0 =>
          have hcurBox := leaf_approxCycle_boxFeas pre0 hβ0 (fun s hs _ =>
            hstepBox s (by rw [hsp]; exact List.mem_append_left _ hs))
          have h0c := leafBoxFeas_supportedOn P a hleaf hcurBox st.coord
            (by unfold leafSupportMask; rw [ha]; rfl)
          have hboxS := hstepBox st (by rw [hsp]; simp)
          dsimp only [B_a, leafBwenProb] at hboxS; simp only [ha, ↓reduceIte] at hboxS
          have hv0 : st.value = 0 := Rat.le_antisymm hboxS.2 hboxS.1
          have hbnEq : setCoord (approxCycle pre0 β0) st.coord st.value = approxCycle pre0 β0 :=
            funext fun k => by
              unfold setCoord; by_cases h : k = st.coord
              · subst h; simp only [↓reduceIte, hv0, h0c]
              · simp only [h, ↓reduceIte]
          rw [hbnEq] at hih ⊢
          rw [hv0, h0c]; simp only [Rat.sub_self, ratSq, Rat.mul_zero, Rat.zero_add,
            beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact hih
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, Rat.natCast_add]
          have hmv := hstepMove pre0 st tl hsp
          have hsq := rat_sq_le_sq_of_abs_le (a := st.value - approxCycle pre0 β0 st.coord)
            (b := l0CardStopDeltaEff) (by rw [r_abs_nn hδNN]; exact hmv)
          refine r_tr (r_add hsq hih) ?_
          rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul, Rat.add_comm]
          exact Rat.le_refl
    have hfull := htele steps [] (by simp); simp only [approxCycle] at hfull
    exact r_tr hfull (r_mr (Rat.natCast_le_natCast.mpr (rsc_filt_fixed1_le a hcard hcoords))
      (ratSq_nonneg l0CardStopDeltaEff))
  -- Compose `CR-1`'s `l0_rsc_virtual_target_gap_le` + `rsc_corr_diff_sq_le`!
  let S := leafSupportMask a
  let hat : Fin p → RVec p := fun j => setCoord (before j) j (w j)
  have hvg := l0_rsc_virtual_target_gap_le P hrsc a hleaf hcard before hγ
  have hLnn : 0 ≤ l0CardRscLMax n Rg.M_X := r_mn (r_nn n) (ratSq_nonneg Rg.M_X)
  have hLbd : ∀ j : Fin p, S j = true → P.colSq j ≤ l0CardRscLMax n Rg.M_X := fun j _ => by
    unfold l0CardRscLMax BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := P.X i j) (b := Rg.M_X)
      (by rw [r_abs_nn Rg.hMX]; exact Rg.hX i j)
  have hcorr_bd : ∀ j : Fin p, S j = true →
      ratSq (B_a.corr (hat j) j - B_a.corr w j) ≤
        (K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) *
          (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0) :=
            fun j hj => by
    obtain ⟨pre, st, suf, hsp, hcj, hbj⟩ := hBeforeSpec j
    have hpreBox : B_a.BoxFeas (before j) := by
      rw [hbj]; exact leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ =>
        hstepBox s (by rw [hsp]; exact List.mem_append_left _ hs))
    have hhatS : SupportedOn S (hat j) :=
      leafBoxFeas_supportedOn P a hleaf (B_a.setCoord_boxFeas hpreBox j (B_a.coordTarget_boxFeas
        (before j) j))
    have hwS := leafBoxFeas_supportedOn P a hleaf hwBox
    have htri : normSq (vecSub (hat j) w) ≤
        2 * normSq (vecSub (approxCycle steps β0) (hat j)) + 2 *
          normSq (vecSub (approxCycle steps β0) w) := by
      unfold normSq vecSub; rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      refine finSum_le fun k => ?_
      have hsq :=
        rat_sq_add_le_two_mul (hat j k - approxCycle steps β0 k) (approxCycle steps β0 k - w k)
      rw [r_sub_tri,
        show ratSq (hat j k - approxCycle steps β0 k) = ratSq (approxCycle steps β0 k - hat j k) by
          unfold ratSq; rw [← r_neg_sub (approxCycle steps β0 k) (hat j k),
            Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]] at hsq
      exact hsq
    have hfh : normSq (vecSub (approxCycle steps β0) (hat j)) ≤
        ratSq (approxCycle steps β0 j - w j) + actualStepSq steps β0 := by
      have hraw := BwenProblem.normSq_final_sub_hat_le hnodup β0 hsp (w j)
      dsimp only at hraw; rw [hcj] at hraw
      rwa [show hat j = setCoord (approxCycle pre β0) j (w j) by dsimp only [hat]; rw [hbj]]
    have hsingle : ratSq (approxCycle steps β0 j - w j) ≤
      normSq (vecSub (approxCycle steps β0) w) :=
      finSum_le_of_nonneg_single (fun k => ratSq_nonneg _) j
    have hcomb : normSq (vecSub (hat j) w) ≤
        4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0 := by
      have h2 := r_tr htri (r_ar (r_ml (r_tr hfh (r_ar hsingle)) (r_nle 0 2 rfl)))
      refine r_tr h2 ?_
      rw [Rat.mul_add 2,
        show 2 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0 +
          2 * normSq (vecSub (approxCycle steps β0) w) =
          (2 + 2) * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0 by
          rw [Rat.add_mul]; ac_rfl, r_nadd 2 2 4 rfl]
      exact Rat.le_refl
    exact r_tr (rsc_corr_diff_sq_le P hcard hLnn hLbd hhatS hwS hj)
      (r_ml hcomb (r_mn (r_nn K) (ratSq_nonneg _)))
  have hsum_bd : finSum (fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j) else 0) ≤
      (K : Rat) * ((K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) *
        (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0)) := by
    have h1 := finSum_le
      (f := fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j) else 0)
      (g := fun j => if S j then (K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) *
        (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0) else 0)
      fun j => by cases hSj : S j with | true => simp [hcorr_bd j hSj] | false => simp
    rw [finSum_ite_bool_const] at h1
    exact r_tr h1 (r_mr (Rat.natCast_le_natCast.mpr (by exact hcard : finCount S ≤ K))
      (r_mn (r_mn (r_nn K) (ratSq_nonneg _))
        (r_an (r_mn (r_nle 0 4 rfl) (normSq_nonneg _))
          (r_mn (r_nle 0 2 rfl) (actualStepSq_nonneg steps β0)))))
  have hm1 := r_ml hsum_bd (rat_div_nonneg (r_nle 0 1 rfl) (rat_mul_pos (r_nlt 0 2 rfl) hμPos))
  have hne : μK ≠ 0 := Rat.ne_of_gt hμPos
  have hm1Eq : (1 / (2 * μK)) * ((K : Rat) * ((K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) *
      (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0))) =
      ((K : Rat) * (K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) / μK) *
        (actualStepSq steps β0 + 2 * normSq (vecSub (approxCycle steps β0) w)) := by
    have halg : ∀ m k l2 nw ns : Rat, m ≠ 0 →
        (1 / (2 * m)) * (k * (k * l2 * (4 * nw + 2 * ns))) =
        (k * k * l2 / m) * (ns + 2 * nw) := fun m k l2 nw ns hm => by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, r_inv_mul_pair (by decide : (2 : Rat) ≠ 0) hm,
        Rat.mul_add (k * l2), Rat.mul_add k, Rat.mul_add (2⁻¹ * m⁻¹),
        Rat.mul_add (k * k * l2 * m⁻¹)]
      have h1 : 2⁻¹ * m⁻¹ * (k * (k * l2 * (4 * nw))) = k * k * l2 * m⁻¹ * (2 * nw) := by
        rw [show 2⁻¹ * m⁻¹ * (k * (k * l2 * (4 * nw))) =
          ((4 : Rat) * 2⁻¹) * (k * k * l2 * m⁻¹ * nw) by ac_rfl,
          ← Rat.div_def 4 2, r_qeq_n 4 2 2 rfl]; ac_rfl
      have h2 : 2⁻¹ * m⁻¹ * (k * (k * l2 * (2 * ns))) = k * k * l2 * m⁻¹ * ns := by
        rw [show 2⁻¹ * m⁻¹ * (k * (k * l2 * (2 * ns))) =
          (2⁻¹ * (2 : Rat)) * (k * k * l2 * m⁻¹ * ns) by ac_rfl,
          Rat.inv_mul_cancel _ (by decide), Rat.one_mul]
      rw [h1, h2, Rat.add_comm]
    exact halg μK (K : Rat) (ratSq (l0CardRscLMax n Rg.M_X)) _ _ hne
  rw [hm1Eq] at hm1
  have hm2 := r_ml (r_add hActSq (r_ml hΔ2 (r_nle 0 2 rfl)))
    (rat_div_nonneg (r_mn (r_mn (r_nn K) (r_nn K)) (ratSq_nonneg (l0CardRscLMax n Rg.M_X))) hμPos)
  have htot := r_add hEw (r_tr hvg (r_tr hm1 hm2))
  rw [r_sub_tri] at htot
  unfold l0CardRscStopSubopt; dsimp only [B_a, S, w, hat, εc] at htot ⊢
  rwa [← Rat.mul_assoc 2 (K : Rat)] at htot

/-! ## 3. Exact Rational Frank-Wolfe Primal-to-Dual-Gap Bound (ZERO `βstar` Existence!) -/

/-- **Zero-`βstar` Frank-Wolfe Primal-to-Dual-Gap Bound (`<= std3`):**
For ANY `β ∈ BoxFeas B_a` with `∀ γ, B_a.BoxFeas γ → B_a.obj β - B_a.obj γ ≤ eps`, and ANY `0 < η`,
`B_a.obj β - B_a.dualObj (B_a.res β) ≤ (2 + 2 * B_a.boxDiamSq * F_S / η) * eps + η / 2`! -/
theorem l0_rsc_dualGap_of_forall_subopt {n p : Nat} (P : L0BwenProb n p)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec)
    {β : RVec p} (hβ : (leafBwenProb P a).BoxFeas β) {eps η : Rat} (hη : 0 < η)
    (hsub : ∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
      (leafBwenProb P a).obj β - (leafBwenProb P a).obj γ ≤ eps) :
    let B_a := leafBwenProb P a
    let F_S := finSum (fun j : Fin p => if a j = .fixed1 then P.colSq j else 0)
    B_a.obj β - B_a.dualObj (B_a.res β) ≤ (2 + 2 * B_a.boxDiamSq * F_S / η) * eps + η / 2 := by
  intro B_a F_S
  have hepsNN : 0 ≤ eps := by have h := hsub β hβ; rwa [Rat.sub_self] at h
  let G := B_a.obj β - B_a.dualObj (B_a.res β)
  have hGnn : 0 ≤ G := r_sub_nn (B_a.bwen_weak_duality hβ (B_a.res β))
  -- Attain `conjCoord` at each coordinate `j` to form the Frank-Wolfe vertex `z ∈ BoxFeas B_a`!
  have hzEx : ∀ j : Fin p, ∃ zj : Rat, (B_a.lo j ≤ zj ∧ zj ≤ B_a.hi j) ∧
      B_a.conjCoord j (B_a.corr β j) = B_a.corr β j * zj - B_a.penCoord j zj :=
    fun j => B_a.conjCoord_attained j (B_a.corr β j)
  let z : RVec p := fun j => Classical.choose (hzEx j)
  have hzSpec := fun j => Classical.choose_spec (hzEx j)
  have hzFeas : B_a.BoxFeas z := fun j => (hzSpec j).1
  have hGeq : G = finSum (fun j : Fin p =>
      B_a.penCoord j (β j) - B_a.penCoord j (z j) + B_a.corr β j * (z j - β j)) := by
    have hdec := B_a.dualGap_decomposition β (B_a.res β)
    have hres0 : normSq (vecSub (B_a.res β) (B_a.res β)) = 0 := by
      unfold normSq vecSub ratSq
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by rw [Rat.sub_self, Rat.mul_zero]),
        finSum_zero]
    rw [hres0] at hdec; unfold BwenProblem.dualGap at hdec
    dsimp only [G]; rw [hdec, Rat.mul_zero, Rat.zero_add]
    refine finSum_congr fun j => ?_
    have hzj := (hzSpec j).2
    have hcorrEq : B_a.xtVec (B_a.res β) j = B_a.corr β j := rfl
    rw [hcorrEq, hzj, r_mul_sub]; dsimp only [z]; simp only [Rat.sub_eq_add_neg]; ac_rfl
  have hMvBd : normSq (vecSub (B_a.matVec z) (B_a.matVec β)) ≤ F_S * B_a.boxDiamSq := by
    have hsubD : ∀ j : Fin p, ratSq (z j - β j) ≤ ratSq (B_a.hi j - B_a.lo j) := fun j => by
      have ⟨h1, h2⟩ := hzFeas j; have ⟨h3, h4⟩ := hβ j
      have hab : (z j - β j).abs ≤ B_a.hi j - B_a.lo j :=
        rat_abs_le_iff.mpr ⟨by rw [r_neg_sub]; exact r_sub h1 h4, r_sub h2 h3⟩
      have hhlNN : 0 ≤ B_a.hi j - B_a.lo j := r_sub_nn (r_tr h3 h4)
      exact rat_sq_le_sq_of_abs_le (a := z j - β j) (b := B_a.hi j - B_a.lo j)
        (by rw [r_abs_nn hhlNN]; exact hab)
    have hnsD : normSq (vecSub z β) ≤ B_a.boxDiamSq := finSum_le hsubD
    have hrow : ∀ i : Fin n, ratSq (B_a.matVec z i - B_a.matVec β i) ≤
        finSum (fun j : Fin p => if a j = .fixed1 then ratSq (P.X i j) else 0) *
          normSq (vecSub z β) :=
      fun i => by
        let rowS : RVec p := fun j => if a j = .fixed1 then P.X i j else 0
        have heq : B_a.matVec z i - B_a.matVec β i = dot rowS (vecSub z β) := by
          unfold BwenProblem.matVec dot vecSub; rw [← finSum_sub]; refine finSum_congr fun j => ?_
          dsimp only [rowS]; cases ha : a j with
          | undec => exact absurd ha (hleaf j)
          | fixed1 =>
            simp only [↓reduceIte]; change P.X i j * z j - P.X i j * β j = _
            exact (r_mul_sub _ _ _).symm
          | fixed0 =>
            have h01 :=
              leafBoxFeas_supportedOn P a hleaf hzFeas j (by unfold leafSupportMask; rw [ha]; rfl)
            have h02 :=
              leafBoxFeas_supportedOn P a hleaf hβ j (by unfold leafSupportMask; rw [ha]; rfl)
            simp only [reduceCtorEq, ↓reduceIte, h01, h02, Rat.mul_zero, Rat.sub_self]
        have hns : normSq rowS = finSum (fun j : Fin p => if a j =
          .fixed1 then ratSq (P.X i j) else 0) := by
          unfold normSq; exact finSum_congr fun j => by dsimp only [rowS]; split <;> simp [ratSq]
        rw [heq, ← hns]; exact cauchy_schwarz_sq rowS (vecSub z β)
    have hswap : finSum (fun i : Fin n =>
        finSum (fun j : Fin p => if a j = .fixed1 then ratSq (P.X i j) else 0) *
          normSq (vecSub z β)) =
        F_S * normSq (vecSub z β) := by
      rw [show finSum (fun i : Fin n => finSum (fun j : Fin p =>
          if a j = .fixed1 then ratSq (P.X i j) else 0) * normSq (vecSub z β)) =
          normSq (vecSub z β) * finSum (fun i : Fin n =>
            finSum (fun j : Fin p => if a j = .fixed1 then ratSq (P.X i j) else 0)) by
        rw [← finSum_mul_left]; exact finSum_congr fun _ => Rat.mul_comm _ _, finSum_swap]
      rw [finSum_congr (g := fun j : Fin p => if a j = .fixed1 then P.colSq j else 0) fun j => by
        by_cases h1 : a j = .fixed1
        · simp [h1, BwenProblem.colSq, normSq, BwenProblem.col]
        · simp [h1, finSum_zero]]; exact Rat.mul_comm _ _
    have hFSnn : 0 ≤ F_S := finSum_nonneg fun j => by
      by_cases h1 : a j = .fixed1 <;> simp [h1, BwenProblem.colSq, normSq_nonneg]
    have h1 : normSq (vecSub (B_a.matVec z) (B_a.matVec β)) ≤ F_S * normSq (vecSub z β) := by
      change finSum (fun i => ratSq (B_a.matVec z i - B_a.matVec β i)) ≤ _; rw [← hswap]
      exact finSum_le hrow
    exact r_tr h1 (r_ml hnsD hFSnn)
  -- For any `t ∈ [0, 1]`, `t * G - (t² / 2) * (F_S * B_a.boxDiamSq) ≤ eps`!
  let M := B_a.boxDiamSq * F_S
  have hMnn : 0 ≤ M := r_mn B_a.boxDiamSq_nonneg (finSum_nonneg fun j => by
    by_cases h1 : a j = .fixed1 <;> simp [h1, BwenProblem.colSq, normSq_nonneg])
  have hFW : ∀ t : Rat, 0 ≤ t → t ≤ 1 → t * G - (ratSq t / 2) * M ≤ eps := fun t ht0 ht1 => by
    let γt : RVec p := fun j => (1 - t) * β j + t * z j
    have hγt : B_a.BoxFeas γt := fun j => by
      have ⟨h1, h2⟩ := hβ j; have ⟨h3, h4⟩ := hzFeas j
      have h1mt : 0 ≤ 1 - t := r_sub_nn ht1
      have hid : ∀ x : Rat, (1 - t) * x + t * x = x := fun x => by
        rw [← Rat.add_mul, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
          Rat.one_mul]
      exact ⟨by rw [← hid (B_a.lo j)]; exact r_add (r_ml h1 h1mt) (r_ml h3 ht0),
             by rw [← hid (B_a.hi j)]; exact r_add (r_ml h2 h1mt) (r_ml h4 ht0)⟩
    have hexp := B_a.obj_sub_expansion γt β
    have hlinComb : ∀ t' b c : Rat, (1 - t') * b + t' * c - b = t' * (c - b) := fun t' b c => by
      rw [r_sub_mul, Rat.one_mul, r_mul_sub]
      simp only [Rat.sub_eq_add_neg]
      rw [show b + -(t' * b) + t' * c + -b = (b + -b) + (t' * c + -(t' * b)) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add]
    have hdiffMv : normSq (vecSub (B_a.matVec γt) (B_a.matVec β)) =
        ratSq t * normSq (vecSub (B_a.matVec z) (B_a.matVec β)) := by
      have h1 : ∀ i : Fin n, B_a.matVec γt i - B_a.matVec β i =
          t * (B_a.matVec z i - B_a.matVec β i) := fun i => by
        unfold BwenProblem.matVec; rw [← finSum_sub, ← finSum_sub, ← finSum_mul_left]
        exact finSum_congr fun j => by
          dsimp only [γt]; rw [← r_mul_sub, hlinComb, ← r_mul_sub]; ac_rfl
      unfold normSq vecSub; rw [← finSum_mul_left]
      exact finSum_congr fun i => by rw [h1 i]; unfold ratSq; ac_rfl
    have hpenC : finSum (fun j => B_a.penCoord j (γt j) - B_a.penCoord j (β j)) ≤
        t * finSum (fun j => B_a.penCoord j (z j) - B_a.penCoord j (β j)) := by
      rw [← finSum_mul_left]; refine finSum_le fun j => ?_
      have hc := bwen_penCoord_convex B_a hlamNN j (β j) (z j) t ht0 ht1
      have hsub' := r_sub hc (Rat.le_refl (a := B_a.penCoord j (β j)))
      rwa [hlinComb] at hsub'
    have hcorrT : finSum (fun j => B_a.corr β j * (γt j - β j)) =
        t * finSum (fun j => B_a.corr β j * (z j - β j)) := by
      rw [← finSum_mul_left]; exact finSum_congr fun j => by dsimp only [γt]; rw [hlinComb]; ac_rfl
    have hlin : finSum (fun j => B_a.penCoord j (γt j) - B_a.penCoord j (β j)) -
        finSum (fun j => B_a.corr β j * (γt j - β j)) ≤ -t * G := by
      have hnegSum : -finSum (fun j => B_a.penCoord j (z j) - B_a.penCoord j (β j)) =
          finSum (fun j => B_a.penCoord j (β j) - B_a.penCoord j (z j)) := by
        rw [show -finSum (fun j => B_a.penCoord j (z j) - B_a.penCoord j (β j)) =
          (-1 : Rat) * finSum (fun j => B_a.penCoord j (z j) - B_a.penCoord j (β j)) by
            rw [Rat.neg_mul, Rat.one_mul],
          ← finSum_mul_left]
        exact finSum_congr fun _ => by rw [Rat.neg_mul, Rat.one_mul, r_neg_sub]
      rw [hGeq, hcorrT, show finSum (fun j => B_a.penCoord j (β j) - B_a.penCoord j (z j) +
          B_a.corr β j * (z j - β j)) =
          -finSum (fun j => B_a.penCoord j (z j) - B_a.penCoord j (β j)) +
            finSum (fun j => B_a.corr β j * (z j - β j)) by rw [hnegSum, finSum_add]]
      rw [Rat.neg_mul, Rat.mul_add, Rat.mul_neg, Rat.neg_add, Rat.neg_neg, ← Rat.sub_eq_add_neg]
      exact r_sub hpenC Rat.le_refl
    have hsubT := hsub γt hγt
    have hmvT := r_ml hMvBd (rat_div_nonneg (ratSq_nonneg t) (r_nlt 0 2 rfl))
    rw [show ratSq t / 2 * normSq (vecSub (B_a.matVec z) (B_a.matVec β)) =
      (1 / 2) * (ratSq t * normSq (vecSub (B_a.matVec z) (B_a.matVec β))) by
        rw [r_div2_eq]; ac_rfl,
      show ratSq t / 2 * (F_S * B_a.boxDiamSq) = (ratSq t / 2) * M by
        dsimp only [M]; ac_rfl] at hmvT
    rw [hdiffMv] at hexp
    have hexpLe : B_a.obj γt - B_a.obj β ≤ (ratSq t / 2) * M + -t * G := by
      rw [hexp, show (1 / 2) * (ratSq t * normSq (vecSub (B_a.matVec z) (B_a.matVec β))) -
        finSum (fun j => B_a.corr β j * (γt j - β j)) +
        finSum (fun j => B_a.penCoord j (γt j) - B_a.penCoord j (β j)) =
        (1 / 2) * (ratSq t * normSq (vecSub (B_a.matVec z) (B_a.matVec β))) +
        (finSum (fun j => B_a.penCoord j (γt j) - B_a.penCoord j (β j)) -
          finSum (fun j => B_a.corr β j * (γt j - β j))) by
        simp only [Rat.sub_eq_add_neg]; ac_rfl]
      exact r_add hmvT hlin
    have hneg := Rat.neg_le_neg hexpLe
    rw [r_neg_sub, Rat.neg_add, Rat.neg_mul, Rat.neg_neg, Rat.add_comm,
      ← Rat.sub_eq_add_neg] at hneg
    exact r_tr hneg hsubT
  -- Optimize `t ∈ [0, 1]`!
  by_cases hM0 : M = 0
  · have h1 := hFW 1 (r_nle 0 1 rfl) Rat.le_refl
    rw [hM0, Rat.mul_zero, r_sub_zero, Rat.one_mul] at h1
    have hM0' : 2 * B_a.boxDiamSq * F_S = 0 := by
      rw [Rat.mul_assoc 2, show B_a.boxDiamSq * F_S = M from rfl, hM0, Rat.mul_zero]
    rw [hM0', Rat.div_def, Rat.zero_mul, Rat.add_zero]
    have h2 : eps ≤ 2 * eps := by
      have h := r_mr (r_nle 1 2 rfl) hepsNN; rwa [Rat.one_mul] at h
    exact r_tr h1 (r_tr h2 (r_le_add_r (rat_div_nonneg (Rat.le_of_lt hη) (r_nlt 0 2 rfl))))
  · have hMpos : 0 < M := by
      by_cases hlt : 0 < M
      · exact hlt
      · exact absurd (Rat.le_antisymm (Rat.not_lt.mp hlt) hMnn) hM0
    by_cases hle : G ≤ M
    · have ht0 : 0 ≤ G / M := rat_div_nonneg hGnn hMpos
      have ht1 : G / M ≤ 1 := (rat_div_le_iff hMpos).mpr (by rwa [Rat.one_mul])
      have h1 := hFW (G / M) ht0 ht1
      have hneM : M ≠ 0 := Rat.ne_of_gt hMpos
      have hsq : G / M * G - ratSq (G / M) / 2 * M = ratSq G / (2 * M) := by
        unfold ratSq
        rw [Rat.div_def, Rat.div_def, Rat.div_def,
          r_inv_mul_pair (by decide : (2 : Rat) ≠ 0) hneM,
          show G * M⁻¹ * (G * M⁻¹) * 2⁻¹ * M = (1 / 2) * (G * G * M⁻¹) * (M⁻¹ * M) by
            rw [Rat.div_def, Rat.one_mul]; ac_rfl,
          Rat.inv_mul_cancel _ hneM, Rat.mul_one,
          show G * M⁻¹ * G = 1 * (G * G * M⁻¹) by rw [Rat.one_mul]; ac_rfl,
          ← r_sub_mul, r_one_sub_half, Rat.div_def, Rat.one_mul]; ac_rfl
      rw [hsq] at h1
      have hGsq : ratSq G ≤ 2 * M * eps := by
        have h2Mpos := rat_mul_pos (r_nlt 0 2 rfl) hMpos
        have hm := r_ml h1 (Rat.le_of_lt h2Mpos)
        rw [Rat.div_def, Rat.mul_comm (ratSq G), ← Rat.mul_assoc,
          Rat.mul_inv_cancel _ (Rat.ne_of_gt h2Mpos), Rat.one_mul] at hm
        exact hm
      have h2ηPos : 0 < 2 * η := rat_mul_pos (r_nlt 0 2 rfl) hη
      have hyoung : G ≤ ratSq G / (2 * η) + η / 2 := by
        have hsq' := rat_div_nonneg (ratSq_nonneg (G - η)) h2ηPos
        have hneη : η ≠ 0 := Rat.ne_of_gt hη
        have halg : ∀ g h : Rat, h ≠ 0 →
            ratSq (g - h) / (2 * h) = ratSq g / (2 * h) - g + h / 2 := fun g h hh => by
          unfold ratSq
          rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.div_def, Rat.div_def, Rat.div_def,
            r_inv_mul_pair (by decide : (2 : Rat) ≠ 0) hh, r_sub_mul, r_sub_mul, r_sub_mul]
          have h1' : g * h * (2⁻¹ * h⁻¹) = (1 / 2) * g := by
            rw [Rat.div_def, Rat.one_mul,
              show g * h * (2⁻¹ * h⁻¹) = 2⁻¹ * g * (h * h⁻¹) by ac_rfl,
              Rat.mul_inv_cancel _ hh, Rat.mul_one]
          have h2' : h * g * (2⁻¹ * h⁻¹) = (1 / 2) * g := by rw [Rat.mul_comm h g]; exact h1'
          have h3' : h * h * (2⁻¹ * h⁻¹) = h * 2⁻¹ := by
            rw [show h * h * (2⁻¹ * h⁻¹) = h * 2⁻¹ * (h * h⁻¹) by ac_rfl,
              Rat.mul_inv_cancel _ hh, Rat.mul_one]
          rw [h1', h2', h3']
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          have hhalf2 : (1 / 2 : Rat) + 1 / 2 = 1 := by
            rw [← Rat.mul_one (1 / 2 : Rat), ← Rat.mul_add, r_nadd 1 1 2 rfl, r_qmul_n 1 2 2 1 rfl]
          rw [show g * g * (2⁻¹ * h⁻¹) + -((1 / 2) * g) + (-((1 / 2) * g) + h * 2⁻¹) =
            g * g * (2⁻¹ * h⁻¹) + -(((1 / 2) + (1 / 2)) * g) + h * 2⁻¹ by
            rw [Rat.add_mul, Rat.neg_add]; ac_rfl, hhalf2, Rat.one_mul]
        rw [halg G η hneη] at hsq'
        have hadd := r_al (c := G) hsq'
        rw [Rat.add_zero, show G + (ratSq G / (2 * η) - G + η / 2) =
          ratSq G / (2 * η) + η / 2 + (G + -G) by simp only [Rat.sub_eq_add_neg]; ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero] at hadd
        exact hadd
      have hdiv := rat_div_le_div_of_nonneg_right hGsq h2ηPos
      have hneη : η ≠ 0 := Rat.ne_of_gt hη
      have hdivEq : 2 * M * eps / (2 * η) = (M / η) * eps := by
        rw [Rat.div_def, Rat.div_def, r_inv_mul_pair (by decide : (2 : Rat) ≠ 0) hneη,
          show 2 * M * eps * (2⁻¹ * η⁻¹) = ((2 : Rat) * 2⁻¹) * (M * η⁻¹ * eps) by ac_rfl,
          Rat.mul_inv_cancel _ (by decide), Rat.one_mul]
      rw [hdivEq] at hdiv
      have hMη : 0 ≤ (M / η) * eps := r_mn (rat_div_nonneg hMnn hη) hepsNN
      refine r_tr hyoung (r_tr (r_ar hdiv) (r_ar ?_))
      rw [Rat.add_mul 2, show 2 * B_a.boxDiamSq * F_S / η * eps = (M / η) * eps + (M / η) * eps by
        dsimp only [M]; rw [← r_nadd 1 1 2 rfl, Rat.add_mul 1 1, Rat.one_mul, Rat.add_mul,
          Rat.div_def, Rat.div_def, Rat.add_mul, Rat.add_mul]]
      exact r_tr (r_le_add_r hMη) (r_le_add_l (r_mn (r_nle 0 2 rfl) hepsNN))
    · have h1 := hFW 1 (r_nle 0 1 rfl) Rat.le_refl
      have hsq1 : ratSq (1 : Rat) = 1 := by unfold ratSq; exact Rat.mul_one 1
      rw [hsq1, Rat.one_mul] at h1
      have hMG : M ≤ G := Rat.le_of_lt (Rat.not_le.mp hle)
      have hhalf : (1 / 2) * G ≤ eps := by
        have h2 := r_sub (Rat.le_refl (a := G)) (r_ml hMG (r_qnn 1 2 rfl))
        rw [show G - (1 / 2) * G = (1 / 2) * G by
          rw [show G - (1 / 2) * G = (1 - 1 / 2) * G by rw [r_sub_mul, Rat.one_mul],
            r_one_sub_half]] at h2
        exact r_tr h2 h1
      have hG2 : G ≤ 2 * eps := by
        have h2 := r_ml hhalf (r_nle 0 2 rfl)
        rwa [← Rat.mul_assoc, Rat.mul_comm 2 (1 / 2), r_qmul_n 1 2 2 1 rfl, Rat.one_mul] at h2
      have hMη : 0 ≤ (2 * B_a.boxDiamSq * F_S / η) * eps := by
        rw [Rat.mul_assoc 2, show B_a.boxDiamSq * F_S = M from rfl]
        exact r_mn (rat_div_nonneg (r_mn (r_nle 0 2 rfl) hMnn) hη) hepsNN
      rw [Rat.add_mul 2]
      exact r_tr hG2 (r_tr (r_le_add_r hMη)
        (r_le_add_r (rat_div_nonneg (Rat.le_of_lt hη) (r_nlt 0 2 rfl))))

/-! ## 4. Pure-BSS (`ρ = 0`) RSC Logarithmic Leaf Gap Closure (`<= std3`) -/

/-- **Pure-BSS (`ρ = 0`) RSC Leaf Gap Closure (`<= std3`):**
Composes `CR-1`'s `l0_rsc_ccd_log_iters_hit` + `bwen_leaf_dualObj_sub_le_of_res_err_K` +
`l0_rsc_dualGap_of_forall_subopt` to prove `f64_sub_hi(U_1, D_lo) ≤ tol` at EVERY complete leaf
(`nodeFixed1Count a ≤ K`) EVEN WHEN `∀ j, P.rho j = 0`, using ONLY `O(c_rsc * log₂(H0 / tol))`
sweeps and ZERO `βstar` existence hypothesis! -/
theorem l0_card_rsc_leaf_gap_closes {n p K K_sweeps : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) {μK : Rat} (hrsc : RestrictedStrongConvex P K μK)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0) {exactCard : Bool}
    {β_ccd β' : RVec p} {θ' : RVec n} {P_hi U1 D_lo gap_hi tol : Rat}
    (hβccd : (leafBwenProb P a).BoxFeas β_ccd) (hβ' : (leafBwenProb P a).BoxFeas β')
    (hθErr : ∀ i : Fin n, (θ' i - (leafBwenProb P a).res β_ccd i).abs ≤
      l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β)
    (hCcd : (∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
        (leafBwenProb P a).obj β_ccd - (leafBwenProb P a).obj γ ≤
          ratPow (rscCycleFactorQ K μK (l0CardRscLMax n Rg.M_X)) K_sweeps *
            l0LeafH0K n Rg.M_y +
          l0CardRscECyc n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK /
            (1 - rscCycleFactorQ K μK (l0CardRscLMax n Rg.M_X))) ∨
      (∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
        (leafBwenProb P a).obj β_ccd - (leafBwenProb P a).obj γ ≤
          l0CardRscStopSubopt n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK))
    (hNudge : (leafBwenProb P a).obj β' - (leafBwenProb P a).obj β_ccd ≤
      (if exactCard then (3 / 8) * tol + l0CardNudgeErr Rg else 0))
    (hPHi : P_hi ≤ P.primalL0Obj β' +
      l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0)
    (hU1Le : U1 ≤ P_hi)
    (hDLo : P.nodeDualObj a θ' -
      l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ≤ D_lo)
    (hGap : (U1 ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < U1 → gap_hi ≤ (1 + 4 * u64) * (U1 - D_lo) + 4 * eta64))
    (hTolOk : L0CardRscTolOk Rg K μK M_lam0 tol exactCard)
    (hSweeps : l0CardRscIterBound Rg K μK tol ≤ K_sweeps) :
    gap_hi ≤ tol := by
  let B_a := leafBwenProb P a
  have hμPos : 0 < μK := hrsc.1
  have ⟨htolPos, hLinLt, hQuadLt, _⟩ := hTolOk
  have h1uPos : (0 : Rat) < 1 + 4 * u64 :=
    rat_lt_of_lt_of_le (r_nlt 0 1 rfl) (r_le_add_r (r_mn (r_nle 0 4 rfl) r_u))
  let L_max := l0CardRscLMax n Rg.M_X
  have hq := rscCycleFactorQ_bounds (K := K) (L_max := L_max) hμPos
  have hEcycNN := rsc_ecyc_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hμPos
  have hStopNN := rsc_stopSubopt_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hμPos
  have hEcycDivNN : 0 ≤ l0CardRscECyc n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK /
      (1 - rscCycleFactorQ K μK L_max) := rat_div_nonneg hEcycNN (r_sub_pos hq.2)
  let pf := l0CardRscPrimalFloor n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
  have hpfNN : 0 ≤ pf := r_an hEcycDivNN hStopNN
  have h4eLe : 4 * eta64 ≤ l0CardRscLinearFloor Rg K μK M_lam0 exactCard := by
    unfold l0CardRscLinearFloor
    have hthNN : 0 ≤ l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β :=
      r_mn (r_mn (r_mn (r_nle 0 2 rfl) (r_nn n)) (l0LeafMrHatK_nonneg K Rg.hMy Rg.hMX Rg.hMβ))
        (l0LeafDeltaR0K_nonneg K Rg.hMy Rg.hMX Rg.hMβ)
    have hprNN := l0LeafPrimalFpErrK_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hMl0NN
    have hduNN := l0CardDualFpErrK_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hMl0NN
    have hnuNN : 0 ≤ (if exactCard then l0CardNudgeErr Rg else 0) := by
      cases exactCard
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
      · simp only [↓reduceIte]; exact CompleteSpecs.l0CardNudgeErr_nonneg Rg
    exact r_le_add_l (r_mn (Rat.le_of_lt h1uPos)
      (r_an (r_mn (r_nle 0 2 rfl) hpfNN) (r_an (r_an (r_an hthNN hprNN) hduNN) hnuNN)))
  have hLinLt8 : l0CardRscLinearFloor Rg K μK M_lam0 exactCard < tol / 8 := by
    rw [Rat.lt_div_iff (r_nlt 0 8 rfl), Rat.mul_comm]; exact hLinLt
  by_cases hle : U1 ≤ D_lo
  · have hg := hGap.1 hle
    have hlfNN : 0 ≤ l0CardRscLinearFloor Rg K μK M_lam0 exactCard :=
      r_tr (r_mn (r_nle 0 4 rfl) r_e) h4eLe
    have h18 : l0CardRscLinearFloor Rg K μK M_lam0 exactCard ≤
        8 * l0CardRscLinearFloor Rg K μK M_lam0 exactCard := by
      have h := r_mr (r_nle 1 8 rfl) hlfNN; rwa [Rat.one_mul] at h
    exact Rat.le_of_lt (rat_lt_of_le_of_lt (r_tr hg (r_tr h4eLe h18)) hLinLt)
  have hg := hGap.2 (Rat.not_le.mp hle)
  -- Bound `D_S ≤ l0CardRscDMax K Rg.M_β` and `F_S ≤ l0CardRscFMax n K Rg.M_X`:
  have hDLe : B_a.boxDiamSq ≤ l0CardRscDMax K Rg.M_β := by
    unfold BwenProblem.boxDiamSq l0CardRscDMax
    have hs := finSum_le (f := fun j : Fin p => ratSq (B_a.hi j - B_a.lo j))
      (g := fun j : Fin p => if a j == .fixed1 then 4 * ratSq Rg.M_β else 0) fun j => by
        cases ha : a j with
        | undec => exact absurd ha (hleaf j)
        | fixed0 =>
          change ratSq (B_a.hi j - B_a.lo j) ≤
            if (NodeState.fixed0 == NodeState.fixed1) then _ else 0
          simp only [show (NodeState.fixed0 == NodeState.fixed1) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          dsimp only [B_a, leafBwenProb]
          simp only [ha, ↓reduceIte, Rat.sub_self, ratSq, Rat.mul_zero]
          exact Rat.le_refl
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte]
          have ⟨hloA, hhiA⟩ := Rg.hbox j; rw [rat_abs_le_iff] at hloA hhiA
          have h1 : (B_a.hi j - B_a.lo j).abs ≤ 2 * Rg.M_β := by
            dsimp only [B_a, leafBwenProb]; simp only [ha, reduceCtorEq, ↓reduceIte]
            rw [rat_abs_le_iff]
            have h2m : 2 * Rg.M_β = Rg.M_β + Rg.M_β := by
              rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
            refine ⟨?_, ?_⟩
            · rw [h2m, Rat.neg_add, Rat.sub_eq_add_neg]
              exact r_add hhiA.1 (Rat.neg_le_neg hloA.2)
            · rw [h2m, Rat.sub_eq_add_neg]
              exact r_add hhiA.2 (by have h := Rat.neg_le_neg hloA.1; rwa [Rat.neg_neg] at h)
          have h2MβNN : 0 ≤ 2 * Rg.M_β := r_mn (r_nle 0 2 rfl) Rg.hMβ
          have hsq := rat_sq_le_sq_of_abs_le (a := B_a.hi j - B_a.lo j) (b := 2 * Rg.M_β)
            (by rw [r_abs_nn h2MβNN]; exact h1)
          rwa [show ratSq (2 * Rg.M_β) = 4 * ratSq Rg.M_β by
            unfold ratSq; rw [show 2 * Rg.M_β * (2 * Rg.M_β) = (2 * 2) * (Rg.M_β * Rg.M_β) by
              ac_rfl, r_nmul 2 2 4 rfl]] at hsq
    rw [finSum_ite_bool_const] at hs
    have h2 := r_tr hs (r_mr (Rat.natCast_le_natCast.mpr
      (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K))
      (r_mn (r_nle 0 4 rfl) (ratSq_nonneg Rg.M_β)))
    rwa [show (K : Rat) * (4 * ratSq Rg.M_β) = 4 * (K : Rat) * ratSq Rg.M_β by ac_rfl] at h2
  let F_S := finSum (fun j : Fin p => if a j = .fixed1 then P.colSq j else 0)
  have hFLe : F_S ≤ l0CardRscFMax n K Rg.M_X := by
    dsimp only [F_S]; unfold l0CardRscFMax
    have hs := finSum_le (f := fun j : Fin p => if a j = .fixed1 then P.colSq j else 0)
      (g := fun j : Fin p => if a j == .fixed1 then (n : Rat) * ratSq Rg.M_X else 0) fun j => by
        cases ha : a j with
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte]
          unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
          exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := P.X i j) (b := Rg.M_X)
            (by rw [r_abs_nn Rg.hMX]; exact Rg.hX i j)
        | fixed0 => simp only [reduceCtorEq, ↓reduceIte, beq_iff_eq]; exact Rat.le_refl
        | undec => simp only [reduceCtorEq, ↓reduceIte, beq_iff_eq]; exact Rat.le_refl
    rw [finSum_ite_bool_const] at hs
    have h2 := r_tr hs (r_mr (Rat.natCast_le_natCast.mpr
      (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K))
      (r_mn (r_nn n) (ratSq_nonneg Rg.M_X)))
    rwa [show (K : Rat) * ((n : Rat) * ratSq Rg.M_X) = (n : Rat) * (K : Rat) * ratSq Rg.M_X by
      ac_rfl] at h2
  let DF := l0CardRscDMax K Rg.M_β * l0CardRscFMax n K Rg.M_X
  have hDFnn : 0 ≤ DF :=
    r_mn (r_mn (r_mn (r_nle 0 4 rfl) (r_nn K)) (ratSq_nonneg Rg.M_β))
      (r_mn (r_mn (r_nn n) (r_nn K)) (ratSq_nonneg Rg.M_X))
  have hDFLe : B_a.boxDiamSq * F_S ≤ DF :=
    rat_mul_le_mul B_a.boxDiamSq_nonneg (finSum_nonneg fun j => by
      by_cases h1 : a j = .fixed1 <;> simp [h1, BwenProblem.colSq, normSq_nonneg]) hDLe hFLe
  -- Compose `CR-1`'s `l0_rsc_ccd_log_iters_hit` for the geometric sweep term!
  let A_rsc := 2 + 16 * DF / tol
  have hApos : 0 < A_rsc :=
    rat_lt_of_lt_of_le (r_nlt 0 2 rfl)
      (r_le_add_r (rat_div_nonneg (r_mn (r_nle 0 16 rfl) hDFnn) htolPos))
  let epsTarget := (tol / 8) / ((1 + 4 * u64) * A_rsc)
  have htol8Pos : 0 < tol / 8 := rat_div_pos htolPos (r_nlt 0 8 rfl)
  have hEpsPos : 0 < epsTarget := rat_div_pos htol8Pos (rat_mul_pos h1uPos hApos)
  have hH0nn : 0 ≤ l0LeafH0K n Rg.M_y :=
    r_mn (r_mn (r_qnn 1 2 rfl) (r_nn n)) (ratSq_nonneg Rg.M_y)
  have hHit := l0_rsc_ccd_log_iters_hit (K := K) (T := K_sweeps) (L_max := L_max)
    (H0 := l0LeafH0K n Rg.M_y) (eps := epsTarget) hμPos hH0nn hEpsPos
    (Nat.le_trans (Nat.le_max_right 1 _) hSweeps)
  -- Unified primal suboptimality bound `≤ epsTarget + l0CardRscPrimalFloor` (both branches!):
  have hSubAll : ∀ γ : RVec p, B_a.BoxFeas γ → B_a.obj β_ccd - B_a.obj γ ≤ epsTarget + pf := by
    intro γ hγ
    rcases hCcd with hGeom | hStop
    · have h1 := r_tr (hGeom γ hγ) (r_ar hHit)
      dsimp only [pf]; unfold l0CardRscPrimalFloor
      rw [← Rat.add_assoc]; exact r_tr h1 (r_le_add_r hStopNN)
    · have h1 := hStop γ hγ
      dsimp only [pf]; unfold l0CardRscPrimalFloor
      exact r_tr h1 (r_tr (r_le_add_l hEcycDivNN) (r_le_add_l (Rat.le_of_lt hEpsPos)))
  -- Apply Frank-Wolfe dual-gap bound with `η = tol / 8`!
  have hFW := l0_rsc_dualGap_of_forall_subopt P Rg.hlamNN a hleaf hβccd htol8Pos hSubAll
  have hneTol : tol ≠ 0 := Rat.ne_of_gt htolPos
  have hA_le : 2 + 2 * B_a.boxDiamSq * F_S / (tol / 8) ≤ A_rsc := by
    have h1 := rat_div_le_div_of_nonneg_right (a := 2 * B_a.boxDiamSq * F_S) (b := 2 * DF)
      (by rw [Rat.mul_assoc 2]; exact r_ml hDFLe (r_nle 0 2 rfl)) htol8Pos
    have hdivEq : 2 * DF / (tol / 8) = 16 * DF / tol := by
      have hinv : (tol / 8)⁻¹ = 8 * tol⁻¹ := by
        have hm : (tol / 8) * (8 * tol⁻¹) = 1 := by
          rw [Rat.div_def, show tol * 8⁻¹ * (8 * tol⁻¹) = (tol * tol⁻¹) * (8⁻¹ * 8) by ac_rfl,
            Rat.mul_inv_cancel _ hneTol, Rat.inv_mul_cancel _ (by decide), Rat.mul_one]
        have h := congrArg ((tol / 8)⁻¹ * ·) hm
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt htol8Pos),
          Rat.one_mul, Rat.mul_one] at h; exact h.symm
      rw [Rat.div_def, hinv, Rat.div_def,
        show 2 * DF * (8 * tol⁻¹) = (2 * 8) * DF * tol⁻¹ by ac_rfl, r_nmul 2 8 16 rfl]
    rw [hdivEq] at h1; exact r_al h1
  have hEpsPfNN : 0 ≤ epsTarget + pf := r_an (Rat.le_of_lt hEpsPos) hpfNN
  have hDG : B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd) ≤ A_rsc * (epsTarget + pf) + tol / 16 := by
    have h16eq : (tol / 8) / 2 = tol / 16 := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.mul_assoc tol,
        ← r_inv_mul_pair (by decide : (8 : Rat) ≠ 0) (by decide : (2 : Rat) ≠ 0),
        r_nmul 8 2 16 rfl]
    rw [h16eq] at hFW
    exact r_tr hFW (r_ar (r_mr hA_le hEpsPfNN))
  have hMrHatLe : l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β ≤
      l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β := by
    unfold l0LeafMrHatK l0LeafDeltaR0K l0LeafDeltaRMaxK
    have hmr := l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ
    exact r_al (r_add
      (r_mr (r_nle 4 24 rfl) (r_mn (r_mn (r_nn K) r_u) hmr) |> fun h => by
        rwa [← Rat.mul_assoc 4, ← Rat.mul_assoc 4, ← Rat.mul_assoc 24, ← Rat.mul_assoc 24] at h)
      (r_mr (r_nle 4 12 rfl) (r_mn (r_nn K) r_e) |> fun h => by
        rwa [← Rat.mul_assoc 4, ← Rat.mul_assoc 12] at h))
  have hLip := bwen_leaf_dualObj_sub_le_of_res_err_K (MrHatK := l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β)
    P a hleaf hcard Rg.hMX Rg.hMy Rg.hMβ (l0LeafDeltaR0K_nonneg K Rg.hMy Rg.hMX Rg.hMβ)
    Rg.hX Rg.hy Rg.hbox hβccd hMrHatLe hθErr
  have hL0Gap := (l0_leaf_complete_of_bwen_subproblem P a hleaf β' θ' (B_a.obj β' - B_a.dualObj θ')
    hβ' Rat.le_refl).2.2
  have hDiff : U1 - D_lo ≤ A_rsc * (epsTarget + pf) + tol / 16 +
      (if exactCard then (3 / 8) * tol + l0CardNudgeErr Rg else 0) +
      l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
      l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
      l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 := by
    have h1 := r_sub (r_tr hU1Le hPHi) hDLo
    have h2 : P.primalL0Obj β' + l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0
        - (P.nodeDualObj a θ' - l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0) =
        (P.primalL0Obj β' - P.nodeDualObj a θ') +
        l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
        l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    have h3 : B_a.obj β' - B_a.dualObj θ' =
        (B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd)) +
        (B_a.obj β' - B_a.obj β_ccd) +
        (B_a.dualObj (B_a.res β_ccd) - B_a.dualObj θ') := by
      simp only [Rat.sub_eq_add_neg]
      rw [show B_a.obj β_ccd + -B_a.dualObj (B_a.res β_ccd) + (B_a.obj β' + -B_a.obj β_ccd) +
          (B_a.dualObj (B_a.res β_ccd) + -B_a.dualObj θ') =
          B_a.obj β' + -B_a.dualObj θ' +
          ((B_a.obj β_ccd + -B_a.obj β_ccd) +
            (-B_a.dualObj (B_a.res β_ccd) + B_a.dualObj (B_a.res β_ccd))) by ac_rfl,
        Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.add_zero]
    rw [h2] at h1
    have h4 := r_tr hL0Gap (by rw [h3]; exact r_add (r_add hDG hNudge) hLip)
    exact r_tr h1 (r_ar (r_ar h4))
  have hm := r_ml hDiff (Rat.le_of_lt h1uPos)
  have hEpsTerm : (1 + 4 * u64) * (A_rsc * epsTarget) = tol / 8 := by
    dsimp only [epsTarget]
    rw [← Rat.mul_assoc (1 + 4 * u64) A_rsc, Rat.mul_comm ((1 + 4 * u64) * A_rsc),
      Rat.div_mul_cancel (Rat.ne_of_gt (rat_mul_pos h1uPos hApos))]
  have hQuadTerm : (1 + 4 * u64) * ((16 * DF / tol) * pf) < tol / 8 := by
    have hltNum : (1 + 4 * u64) * 16 * DF * pf < (tol / 8) * tol := by
      unfold l0CardRscQuadFloor ratSq at hQuadLt
      rw [Rat.div_def, show tol * 8⁻¹ * tol = tol * tol / 8 by rw [Rat.div_def]; ac_rfl,
        Rat.lt_div_iff (r_nlt 0 8 rfl), Rat.mul_comm]
      exact hQuadLt
    have hinvPos : 0 < 1 / tol := rat_div_pos (r_nlt 0 1 rfl) htolPos
    have hmul := Rat.mul_lt_mul_of_pos_right hltNum hinvPos
    rw [show (1 + 4 * u64) * 16 * DF * pf * (1 / tol) = (1 + 4 * u64) * ((16 * DF / tol) * pf) by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl,
      show (tol / 8) * tol * (1 / tol) = tol / 8 by
        rw [Rat.div_def 1 tol, Rat.one_mul, Rat.mul_assoc (tol / 8), Rat.mul_inv_cancel _ hneTol,
          Rat.mul_one]] at hmul
    exact hmul
  have hu4 : 4 * u64 ≤ 1 / 3 := by
    have h := r_ml u64_mul_32_le_quarter (r_qnn 1 8 rfl)
    rw [← Rat.mul_assoc, r_qmul_n 1 8 32 4 rfl] at h
    refine r_tr h (r_tr ?_ (r_qle 1 32 1 3 rfl))
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.one_mul,
      ← r_inv_mul_pair (by decide : (8 : Rat) ≠ 0) (by decide : (4 : Rat) ≠ 0), r_nmul 8 4 32 rfl]
    exact Rat.le_refl
  have h1u43 : 1 + 4 * u64 ≤ 4 / 3 := by
    have h := r_al (c := (1 : Rat)) hu4
    have h13 : (1 : Rat) + 1 / 3 = 4 / 3 := by
      have h' := congrArg (· + (1 / 3 : Rat)) (r_qeq_n 3 3 1 rfl).symm
      rwa [Rat.div_def 3 3, Rat.div_def 1 3, ← Rat.add_mul, r_nadd 3 1 4 rfl, ← Rat.div_def] at h'
    rwa [h13] at h
  have h16 : (1 + 4 * u64) * (tol / 16) ≤ tol / 8 := by
    have h1u2 : 1 + 4 * u64 ≤ 2 := r_tr h1u43 (by
      rw [rat_div_le_iff (r_nlt 0 3 rfl), r_nmul 2 3 6 rfl]; exact r_nle 4 6 rfl)
    have h := r_mr h1u2 (rat_div_nonneg (Rat.le_of_lt htolPos) (r_nlt 0 16 rfl))
    rwa [show 2 * (tol / 16) = tol / 8 by
      rw [Rat.div_def, Rat.div_def, ← r_nmul 2 8 16 rfl,
        r_inv_mul_pair (by decide : (2 : Rat) ≠ 0) (by decide : (8 : Rat) ≠ 0),
        show 2 * (tol * (2⁻¹ * 8⁻¹)) = ((2 : Rat) * 2⁻¹) * (tol * 8⁻¹) by ac_rfl,
        Rat.mul_inv_cancel _ (by decide), Rat.one_mul]] at h
  have h38 : (1 + 4 * u64) * ((3 / 8) * tol) ≤ tol / 2 := by
    have h := r_mr h1u43 (r_mn (r_qnn 3 8 rfl) (Rat.le_of_lt htolPos))
    rwa [show (4 / 3) * ((3 / 8) * tol) = tol / 2 by
      rw [Rat.div_def, Rat.div_def, Rat.div_def, ← r_nmul 4 2 8 rfl,
        r_inv_mul_pair (by decide : (4 : Rat) ≠ 0) (by decide : (2 : Rat) ≠ 0),
        show 4 * 3⁻¹ * (3 * (4⁻¹ * 2⁻¹) * tol) =
          (4 * 4⁻¹) * (3⁻¹ * 3) * (tol * 2⁻¹) by ac_rfl,
        Rat.mul_inv_cancel _ (by decide), Rat.inv_mul_cancel _ (by decide),
        Rat.mul_one, Rat.one_mul]] at h
  have hlinSplit : (1 + 4 * u64) * (A_rsc * (epsTarget + pf)) =
      (1 + 4 * u64) * (A_rsc * epsTarget) + (1 + 4 * u64) * (2 * pf) +
      (1 + 4 * u64) * ((16 * DF / tol) * pf) := by
    dsimp only [A_rsc]; rw [Rat.mul_add (2 + 16 * DF / tol), Rat.add_mul 2 (16 * DF / tol) pf,
      Rat.mul_add (1 + 4 * u64), Rat.mul_add (1 + 4 * u64), ← Rat.add_assoc]
  have hhalfSum : tol / 8 + tol / 8 + tol / 8 + tol / 8 = tol / 2 := by
    rw [Rat.div_def tol 8, Rat.div_def tol 2, ← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul,
      show tol + tol + tol + tol = 4 * tol by
        rw [← r_nadd 3 1 4 rfl, ← r_nadd 2 1 3 rfl, ← r_nadd 1 1 2 rfl,
          Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul],
      ← r_nmul 4 2 8 rfl,
      r_inv_mul_pair (by decide : (4 : Rat) ≠ 0) (by decide : (2 : Rat) ≠ 0),
      show 4 * tol * (4⁻¹ * 2⁻¹) = (4 * 4⁻¹) * (tol * 2⁻¹) by ac_rfl,
      Rat.mul_inv_cancel _ (by decide), Rat.one_mul]
  have hfullSum : tol / 2 + tol / 2 = tol := by
    rw [r_div2_eq, ← Rat.add_mul,
      show (1 / 2 : Rat) + 1 / 2 = 1 by
        rw [← Rat.mul_one (1 / 2 : Rat), ← Rat.mul_add, r_nadd 1 1 2 rfl, r_qmul_n 1 2 2 1 rfl],
      Rat.one_mul]
  unfold l0CardRscLinearFloor at hLinLt8
  cases exactCard
  · simp only [Bool.false_eq_true, ↓reduceIte, Rat.add_zero] at hm hLinLt8 ⊢
    have hgapLe := r_tr hg (r_ar hm)
    simp only [Rat.mul_add (1 + 4 * u64)] at hgapLe hLinLt8
    rw [hlinSplit, hEpsTerm] at hgapLe
    have hre : tol / 8 + (1 + 4 * u64) * (2 * pf) + (1 + 4 * u64) * ((16 * DF / tol) * pf) +
        (1 + 4 * u64) * (tol / 16) +
        (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
        (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
        (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
        4 * eta64 =
        tol / 8 + (1 + 4 * u64) * (tol / 16) + (1 + 4 * u64) * ((16 * DF / tol) * pf) +
        ((1 + 4 * u64) * (2 * pf) +
          ((1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
            (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0) +
          4 * eta64) := by ac_rfl
    rw [hre] at hgapLe
    have hlt1 : tol / 8 + (1 + 4 * u64) * (tol / 16) + (1 + 4 * u64) * ((16 * DF / tol) * pf) +
        ((1 + 4 * u64) * (2 * pf) +
          ((1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
            (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0) +
          4 * eta64) ≤ tol / 2 := by
      rw [← hhalfSum]
      exact r_add (r_add (r_al h16) (Rat.le_of_lt hQuadTerm)) (Rat.le_of_lt hLinLt8)
    have hle2 : tol / 2 ≤ tol := by
      have h := r_le_add_r (a := tol / 2) (rat_div_nonneg (Rat.le_of_lt htolPos) (r_nlt 0 2 rfl))
      rwa [hfullSum] at h
    exact r_tr (r_tr hgapLe hlt1) hle2
  · simp only [↓reduceIte] at hm hLinLt8 ⊢
    have hgapLe := r_tr hg (r_ar hm)
    simp only [Rat.mul_add (1 + 4 * u64)] at hgapLe hLinLt8
    rw [hlinSplit, hEpsTerm] at hgapLe
    have hre : tol / 8 + (1 + 4 * u64) * (2 * pf) + (1 + 4 * u64) * ((16 * DF / tol) * pf) +
        (1 + 4 * u64) * (tol / 16) +
        ((1 + 4 * u64) * ((3 / 8) * tol) + (1 + 4 * u64) * l0CardNudgeErr Rg) +
        (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
        (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
        (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
        4 * eta64 =
        (tol / 8 + (1 + 4 * u64) * (tol / 16) + (1 + 4 * u64) * ((16 * DF / tol) * pf) +
          ((1 + 4 * u64) * (2 * pf) +
            ((1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
              (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
              (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
              (1 + 4 * u64) * l0CardNudgeErr Rg) +
            4 * eta64)) + (1 + 4 * u64) * ((3 / 8) * tol) := by ac_rfl
    rw [hre] at hgapLe
    have hlt1 : tol / 8 + (1 + 4 * u64) * (tol / 16) + (1 + 4 * u64) * ((16 * DF / tol) * pf) +
        ((1 + 4 * u64) * (2 * pf) +
          ((1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
            (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            (1 + 4 * u64) * l0CardNudgeErr Rg) +
          4 * eta64) ≤ tol / 2 := by
      rw [← hhalfSum]
      exact r_add (r_add (r_al h16) (Rat.le_of_lt hQuadTerm)) (Rat.le_of_lt hLinLt8)
    have hsum := r_add hlt1 h38; rw [hfullSum] at hsum
    exact r_tr hgapLe hsum

#assert_std3 l0_card_rsc_cycle_contraction
#assert_std3 l0_card_rsc_early_stop_subopt
#assert_std3 l0_rsc_dualGap_of_forall_subopt
#assert_std3 l0_card_rsc_leaf_gap_closes

end
end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedRscMath
