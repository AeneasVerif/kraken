/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import Init.Grind

/-!
# `NumOpt.Proofs.Solver.Tier2SglMath`: Pure IEEE-754 Discharge Kit for Group-SGL Blocks

Pure zero-FrameCalc math lemmas (`<= std3`) discharged outside `sym =>` by `Tier2SglRate`:
1. Wide `f64Sqrt` rounding bounds (`≤ pow2Z 1020`), pure-`Rat` Minkowski inequality on `rangeSum`,
   IEEE-754 sum-of-squares accumulation (`sgl_sumSq_step_inv`) & sqrt bounds, midpoint rounding,
   and `+∞` denominator division handling (`ProxInputsOptGoodOrInf`).
2. Singleton SGL (`g1 - g0 = 1`) pure step delivering `Tier2GroupStepOk`.
3. Main-path Loop-1 (`zj`, `sj`, `x_inf`, `s_sq`, `t_hi_sq`, `s_norm`, `t_hi`) and
   52-step bisection (`sgl_bisect_coord_pure`, `sgl_bisect_step_pure`, `sgl_bisect_exit_pure`).
4. Loop-2 coordinate accuracy (`≤ R.ε_sgl = R.ε_blk`) across ALL 4 branches (`uniform_unb`,
   `zero_in_box ∧ s_norm ≤ gw`, `t_star > 0`, `t_star = 0`, including tiny-radius and `γ ≥ 1`),
   plus `sgl_main_assemble_pure` and `sgl_zeroX_assemble_pure` delivering `Tier2GroupStepOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open Float.Model

/-! ## 1. Pure Constants, `+∞` Division, `optClamp`, Minkowski & Sum-of-Squares `f64Sqrt` -/

public theorem f64IsFinite_half : f64IsFinite (0x3FE0000000000000#64) = true := by decide

public theorem f64ValRat_half : f64ValRat (0x3FE0000000000000#64) = 1 / 2 := by
  have h52 : ((2 ^ 52 : Nat) : Rat) = pow2Z 52 := by
    rw [show (52 : Int) = ((52 : Nat) : Int) from rfl, pow2Z_ofNat, pow2Nat_eq_natCast]
  have h1 : f64Sign 0x3FE0000000000000#64 = false := by decide
  have h2 : f64Exp 0x3FE0000000000000#64 = 1022 := by decide
  have h3 : f64Mant 0x3FE0000000000000#64 = 0 := by decide
  unfold f64ValRat f64MagRat; rw [h1, h2, h3]
  simp only [Bool.false_eq_true, ↓reduceIte, show (1022 == 0) = false by decide, Nat.add_zero]
  rw [h52, ← pow2Z_add,
    show (52 : Int) + (((1022 : Nat) : Int) - 1075) = -1 by omega, pow2Z_neg_one]

public theorem f64IsFinite_one_sgl : f64IsFinite (0x3FF0000000000000#64) = true := by decide

public theorem f64ValRat_one_sgl : f64ValRat (0x3FF0000000000000#64) = 1 := f64ValRat_one

private theorem pow2Z_neg_eq (k : Nat) (hk : 0 < k) :
    pow2Z (-(k : Int)) = 1 / ((2 ^ k : Nat) : Rat) :=
  pow2Z_neg_nat_eq k hk

private theorem pow2Z_le_lt_maxFinP_wide {x : Rat} {k : Int}
    (hx : x ≤ pow2Z k) (hk : k ≤ 1020) : x < f64ValRat ivMaxFinP := by
  have hlt : pow2Z 1020 < f64ValRat ivMaxFinP := by
    have h1 := pow2Z_lt_of_lt_z (show (1020 : Int) < 1023 by omega)
    have h2 : pow2Z 1023 < f64ValRat ivMaxFinP := by
      rw [f64ValRat_maxFinP]
      have h52 : pow2Z (52 : Nat) < ((2 ^ 53 - 1 : Nat) : Rat) := by
        rw [pow2Z_nat_eq 52]; decide
      have hmul := Rat.mul_lt_mul_of_pos_right h52 (pow2Z_pos 971)
      have hsum : pow2Z (52 : Nat) * pow2Z 971 = pow2Z 1023 := by rw [← pow2Z_add]; rfl
      rwa [hsum] at hmul
    grind
  have hle : pow2Z k ≤ pow2Z 1020 := pow2Z_le_of_le hk
  grind

private theorem unpack_posInf :
    unpackFloat .d 0x7FF0000000000000#64 = .infinity .positive := rfl

public theorem f64Add_posInf_eq {a : BitVec 64} (ha : f64IsFinite a = true) :
    (UnpackedFloat.add .binary64 (unpackFloat .d a)
      (unpackFloat .d 0x7FF0000000000000#64)).isNaN = false ∧
    f64Add a 0x7FF0000000000000#64 = 0x7FF0000000000000#64 := by
  have hfa : (unpackFloat .d a).isFinite = true := (f64IsFinite_iff_isFinite a).symm.trans ha
  unfold f64Add; rw [unpack_posInf]
  cases hu : unpackFloat .d a <;> rw [hu] at hfa <;> (try cases hfa) <;>
    exact ⟨rfl, rfl⟩

public theorem f64Div_posInf_zero {a : BitVec 64} (ha : f64IsFinite a = true) :
    (UnpackedFloat.div .binary64 (unpackFloat .d a)
      (unpackFloat .d 0x7FF0000000000000#64)).isNaN = false ∧
    f64IsFinite (f64Div a 0x7FF0000000000000#64) = true ∧
    f64ValRat (f64Div a 0x7FF0000000000000#64) = 0 := by
  have hfa : (unpackFloat .d a).isFinite = true := (f64IsFinite_iff_isFinite a).symm.trans ha
  unfold f64Div; rw [unpack_posInf]
  cases hu : unpackFloat .d a <;> rw [hu] at hfa <;> (try cases hfa)
  · rename_i s; cases s <;> refine ⟨rfl, rfl, ?_⟩
    · change f64ValRat 0x8000000000000000#64 = 0; exact f64ValRat_negZero
    · change f64ValRat 0#64 = 0; exact f64ValRat_zero
  · rename_i s m e _; cases s <;> (unfold UnpackedFloat.div; dsimp only; refine ⟨rfl, rfl, ?_⟩)
    · change f64ValRat 0x8000000000000000#64 = 0; exact f64ValRat_negZero
    · change f64ValRat 0#64 = 0; exact f64ValRat_zero

/-- Extended `ProxInputsOptGood` also permitting `aJ = +∞` (tiny-radius `gw / t_star` overflow). -/
@[expose] public def ProxInputsOptGoodOrInf (cJ aJ lpJ lnJ loJ hiJ : BitVec 64) : Prop :=
  ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ ∨
  (aJ = 0x7FF0000000000000#64 ∧
   f64IsFinite cJ = true ∧ f64IsFinite lpJ = true ∧ f64IsFinite lnJ = true ∧
   ¬((9218868437227405312 : Nat) < loJ.toNat % 2 ^ 63) ∧
   ¬((9218868437227405312 : Nat) < hiJ.toNat % 2 ^ 63) ∧
   (f64ValRat lpJ < f64ValRat cJ →
     (UnpackedFloat.sub .binary64 (unpackFloat .d cJ) (unpackFloat .d lpJ)).isNaN = false ∧
     f64IsFinite (f64Sub cJ lpJ) = true) ∧
   (f64ValRat cJ < -f64ValRat lnJ →
     (UnpackedFloat.add .binary64 (unpackFloat .d cJ) (unpackFloat .d lnJ)).isNaN = false ∧
     f64IsFinite (f64Add cJ lnJ) = true))

public theorem vsolvScalarProxStep_posInf {cJ lpJ lnJ loJ hiJ : BitVec 64}
    {loOpt hiOpt : Option Rat}
    (hcF : f64IsFinite cJ = true) (hlpF : f64IsFinite lpJ = true) (hlnF : f64IsFinite lnJ = true)
    (hloD : decodeLoBound loJ = some loOpt) (hhiD : decodeHiBound hiJ = some hiOpt)
    (hbox : optBoundLe loOpt hiOpt = true)
    (hlpNN : 0 ≤ f64ValRat lpJ) (hlnNN : 0 ≤ f64ValRat lnJ)
    (hcBd : (f64ValRat cJ).abs ≤ pow2Z 420) :
    let newB := vsolvScalarProxStep cJ 0x7FF0000000000000#64 lpJ lnJ loJ hiJ
    ProxInputsOptGoodOrInf cJ 0x7FF0000000000000#64 lpJ lnJ loJ hiJ ∧
    f64IsFinite newB = true ∧
    f64ValRat newB = optClamp loOpt hiOpt 0 ∧
    (loSat loOpt (f64ValRat newB) ∧ hiSat hiOpt (f64ValRat newB)) := by
  intro newB
  have hBrP : f64ValRat lpJ < f64ValRat cJ →
      (UnpackedFloat.sub .binary64 (unpackFloat .d cJ) (unpackFloat .d lpJ)).isNaN = false ∧
      f64IsFinite (f64Sub cJ lpJ) = true := by
    intro hlt
    have hnumAbs : (f64ValRat cJ - f64ValRat lpJ).abs ≤ (f64ValRat cJ).abs := by
      rw [rat_abs_of_nn (by grind : 0 ≤ f64ValRat cJ - f64ValRat lpJ),
        rat_abs_of_nn (by grind : 0 ≤ f64ValRat cJ)]; grind
    have ⟨hnn, hno⟩ := fsub_nearestOrOverflow hcF hlpF
    exact ⟨hnn, f64IsFinite_of_nearestOrOverflow_lt hno
      (pow2Z_le_lt_maxFinP_z (Rat.le_trans hnumAbs hcBd) (by omega))⟩
  have hBrN : f64ValRat cJ < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d cJ) (unpackFloat .d lnJ)).isNaN = false ∧
      f64IsFinite (f64Add cJ lnJ) = true := by
    intro hlt
    have hnumAbs : (f64ValRat cJ + f64ValRat lnJ).abs ≤ (f64ValRat cJ).abs := by
      rw [rat_abs_eq, rat_abs_eq]
      simp only [show ¬(0 ≤ f64ValRat cJ + f64ValRat lnJ) by grind,
        show ¬(0 ≤ f64ValRat cJ) by grind, ↓reduceIte]; grind
    have ⟨hnn, hno⟩ := fadd_nearestOrOverflow hcF hlnF
    exact ⟨hnn, f64IsFinite_of_nearestOrOverflow_lt hno
      (pow2Z_le_lt_maxFinP_z (Rat.le_trans hnumAbs hcBd) (by omega))⟩
  have hGood : ProxInputsOptGoodOrInf cJ 0x7FF0000000000000#64 lpJ lnJ loJ hiJ :=
    Or.inr ⟨rfl, hcF, hlpF, hlnF, not_iv_is_nan_of_lo hloD, not_iv_is_nan_of_hi hhiD, hBrP, hBrN⟩
  have hinfGt0 : fcmpLeaf .gt .d 0x7FF0000000000000#64 0#64 = true := by decide
  have hfinV : f64IsFinite newB = true ∧ f64ValRat newB = optClamp loOpt hiOpt 0 := by
    dsimp only [newB]; unfold vsolvScalarProxStep
    simp only [hinfGt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : fcmpLeaf .gt .d cJ lpJ = true
    · simp only [hgt, ↓reduceIte]
      have ⟨_, hsubF⟩ := hBrP ((fcmpLeaf_eq_rat_gt hcF hlpF).mp hgt)
      have ⟨_, hqF, hqV⟩ := f64Div_posInf_zero hsubF
      have ⟨hf, hv⟩ := ivClampOpt_eq_optClamp hqF hloD hhiD hbox
      rw [hqV] at hv; exact ⟨hf, hv⟩
    · have hgtF : fcmpLeaf .gt .d cJ lpJ = false := Bool.eq_false_iff.mpr hgt
      simp only [hgtF, Bool.false_eq_true, ↓reduceIte]
      have hnegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
        rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
      by_cases hlt : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true
      · simp only [hlt, ↓reduceIte]
        have hltR : f64ValRat cJ < -f64ValRat lnJ := by
          have := (fcmpLeaf_eq_rat_lt hcF hnegF).mp hlt; rwa [ivSignMask, f64ValRat_neg] at this
        have ⟨_, haddF⟩ := hBrN hltR
        have ⟨_, hqF, hqV⟩ := f64Div_posInf_zero haddF
        have ⟨hf, hv⟩ := ivClampOpt_eq_optClamp hqF hloD hhiD hbox
        rw [hqV] at hv; exact ⟨hf, hv⟩
      · have hltF : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = false := Bool.eq_false_iff.mpr hlt
        simp only [hltF, Bool.false_eq_true, ↓reduceIte]
        have ⟨hf, hv⟩ := ivClampOpt_eq_optClamp f64IsFinite_zero hloD hhiD hbox
        rw [f64ValRat_zero] at hv; exact ⟨hf, hv⟩
  refine ⟨hGood, hfinV.1, hfinV.2, ?_⟩
  rw [hfinV.2]; exact optClamp_sat hbox 0

public theorem optClamp_zero_abs_le {lo hi : Option Rat} {u : Rat}
    (hbox : optBoundLe lo hi = true) :
    (optClamp lo hi 0).abs ≤ (optClamp lo hi u).abs := by
  have hfeas := optClamp_sat hbox u
  cases lo with
  | none =>
    cases hi with
    | none => simp [optClamp]
    | some h =>
      unfold hiSat at hfeas; unfold optClamp; dsimp only
      by_cases hh : h < 0
      · simp only [hh, ↓reduceIte]
        rw [rat_abs_eq h, rat_abs_eq (if h < u then h else u)]
        have h1 : ¬(0 ≤ h) := by grind
        have h2 : ¬(0 ≤ (if h < u then h else u)) := by split <;> grind
        simp only [h1, h2, ↓reduceIte]; split <;> grind
      · simp [hh]
  | some l =>
    unfold loSat at hfeas
    cases hi with
    | none =>
      unfold optClamp; dsimp only
      by_cases hl : 0 < l
      · simp only [hl, ↓reduceIte]
        rw [rat_abs_eq l, rat_abs_eq (if u < l then l else u)]
        have h1 : 0 ≤ l := by grind
        have h2 : 0 ≤ (if u < l then l else u) := by split <;> grind
        simp only [h1, h2, ↓reduceIte]; split <;> grind
      · simp [hl]
    | some h =>
      unfold hiSat at hfeas; have hlh : l ≤ h := of_decide_eq_true hbox
      unfold optClamp; dsimp only
      by_cases hl : 0 < l
      · have hnh : ¬(h < l) := by grind
        simp only [hl, hnh, ↓reduceIte]
        have hge : l ≤ (if h < (if u < l then l else u) then h else (if u < l then l else u)) := by
          by_cases hu : u < l <;> simp only [hu, ↓reduceIte] <;> split <;> grind
        rw [rat_abs_of_nn (by grind : 0 ≤ l), rat_abs_of_nn (by grind)]; exact hge
      · by_cases hh : h < 0
        · simp only [hl, hh, ↓reduceIte]
          have hle :
              (if h < (if u < l then l else u) then h else (if u < l then l else u)) ≤ h := by
            by_cases hu : u < l <;> simp only [hu, ↓reduceIte] <;> split <;> grind
          rw [rat_abs_eq h, rat_abs_eq]; simp only [show ¬(0 ≤ h) by grind, ↓reduceIte]
          split <;> grind
        · simp [hl, hh]

public theorem optClamp_abs_le_add_feas {lo hi : Option Rat} {u b : Rat}
    (hbox : optBoundLe lo hi = true) (hb : loSat lo b ∧ hiSat hi b) :
    (optClamp lo hi u).abs ≤ u.abs + b.abs := by
  cases lo with
  | none =>
    cases hi with
    | none => unfold optClamp; have := rat_abs_nonneg b; grind
    | some h =>
      unfold hiSat at hb; unfold optClamp; dsimp only
      by_cases hu : h < u
      · simp only [hu, ↓reduceIte]; rw [rat_abs_eq h, rat_abs_eq u, rat_abs_eq b]
        split <;> split <;> split <;> grind
      · simp only [hu, ↓reduceIte]; have := rat_abs_nonneg b; grind
  | some l =>
    unfold loSat at hb
    cases hi with
    | none =>
      unfold optClamp; dsimp only
      by_cases hu : u < l
      · simp only [hu, ↓reduceIte]; rw [rat_abs_eq l, rat_abs_eq u, rat_abs_eq b]
        split <;> split <;> split <;> grind
      · simp only [hu, ↓reduceIte]; have := rat_abs_nonneg b; grind
    | some h =>
      unfold hiSat at hb; have hlh : l ≤ h := of_decide_eq_true hbox
      unfold optClamp; dsimp only
      by_cases hul : u < l
      · have hnh : ¬(h < l) := by grind
        simp only [hul, hnh, ↓reduceIte]
        rw [rat_abs_eq l, rat_abs_eq u, rat_abs_eq b]; split <;> split <;> split <;> grind
      · by_cases huh : h < u
        · simp only [hul, huh, ↓reduceIte]
          rw [rat_abs_eq h, rat_abs_eq u, rat_abs_eq b]; split <;> split <;> split <;> grind
        · simp only [hul, huh, ↓reduceIte]; have := rat_abs_nonneg b; grind

public theorem optClamp_abs_le_of_zero_in_box {lo hi : Option Rat} {u : Rat}
    (hbox : optBoundLe lo hi = true) (h0 : loSat lo 0 ∧ hiSat hi 0) :
    (optClamp lo hi u).abs ≤ u.abs := by
  have h := optClamp_abs_le_add_feas (u := u) hbox h0
  rw [show (0 : Rat).abs = 0 by decide] at h; grind

/-- Pure-`Rat` Minkowski inequality on `rangeSum` (zero `Real.sqrt`!). -/
public theorem rat_minkowski_rangeSum {p g0 g1 : Nat} (hg01 : g0 ≤ g1) (hg1p : g1 ≤ p)
    {u v e : RVec p} {V E : Rat} (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hvSq : rangeSum g0 g1 (fun j => ratSq (v j)) ≤ ratSq V)
    (heSq : rangeSum g0 g1 (fun j => ratSq (e j)) ≤ ratSq E)
    (htri : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → (u j).abs ≤ (v j).abs + (e j).abs) :
    rangeSum g0 g1 (fun j => ratSq (u j)) ≤ ratSq (V + E) := by
  have h1 : rangeSum g0 g1 (fun j => ratSq (u j)) ≤
      rangeSum g0 g1 (fun j => ratSq (v j)) +
      2 * rangeSum g0 g1 (fun j => (v j).abs * (e j).abs) +
      rangeSum g0 g1 (fun j => ratSq (e j)) := by
    have hpt : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 →
        ratSq (u j) ≤ ratSq (v j) + 2 * ((v j).abs * (e j).abs) + ratSq (e j) := fun j h0 h1 => by
      have hsq := rat_sq_le_sq_of_abs_le (a := u j) (b := (v j).abs + (e j).abs)
        (by rw [rat_abs_of_nn (a := (v j).abs + (e j).abs)
              (by have := rat_abs_nonneg (v j); have := rat_abs_nonneg (e j); grind)]
            exact htri j h0 h1)
      have hv2 := rat_abs_sq (v j); have he2 := rat_abs_sq (e j)
      unfold ratSq at hsq hv2 he2 ⊢; grind
    have hsum := rangeSum_le hpt
    have hsplit :
        rangeSum g0 g1 (fun j => ratSq (v j) + 2 * ((v j).abs * (e j).abs) + ratSq (e j)) =
        rangeSum g0 g1 (fun j => ratSq (v j)) +
        2 * rangeSum g0 g1 (fun j => (v j).abs * (e j).abs) +
        rangeSum g0 g1 (fun j => ratSq (e j)) := by
      unfold rangeSum; simp only [← finSum_mul_left, ← finSum_add]
      refine finSum_congr fun j => ?_
      by_cases hr : g0 ≤ j.val ∧ j.val < g1 <;> simp only [hr, ↓reduceIte] <;> grind
    rwa [hsplit] at hsum
  let vs := sliceVec g0 g1 hg1p (fun j => (v j).abs)
  let es := sliceVec g0 g1 hg1p (fun j => (e j).abs)
  have hcs := cauchy_schwarz_sq vs es
  have hnv : normSq vs = rangeSum g0 g1 (fun j => ratSq (v j)) := by
    unfold normSq vs sliceVec
    rw [finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (v j).abs)]
    exact rangeSum_congr fun j _ _ => rat_abs_sq _
  have hne : normSq es = rangeSum g0 g1 (fun j => ratSq (e j)) := by
    unfold normSq es sliceVec
    rw [finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (e j).abs)]
    exact rangeSum_congr fun j _ _ => rat_abs_sq _
  have hdotEq : dot vs es = rangeSum g0 g1 (fun j => (v j).abs * (e j).abs) :=
    finSum_slice_eq_rangeSum hg01 hg1p (fun j => (v j).abs * (e j).abs)
  rw [hnv, hne, hdotEq] at hcs
  have hdotSq : ratSq (rangeSum g0 g1 (fun j => (v j).abs * (e j).abs)) ≤ ratSq (V * E) := by
    have heNN : 0 ≤ rangeSum g0 g1 (fun j => ratSq (e j)) :=
      rangeSum_nonneg fun j _ _ => ratSq_nonneg _
    have ha := Rat.mul_le_mul_of_nonneg_right hvSq heNN
    have hb := Rat.mul_le_mul_of_nonneg_left heSq (ratSq_nonneg V)
    have hc : ratSq V * ratSq E = ratSq (V * E) := by unfold ratSq; grind
    grind
  have hdotLe : rangeSum g0 g1 (fun j => (v j).abs * (e j).abs) ≤ V * E :=
    rat_le_of_sq_le
      (rangeSum_nonneg fun j _ _ => Rat.mul_nonneg (rat_abs_nonneg _) (rat_abs_nonneg _))
      (Rat.mul_nonneg hV hE) hdotSq
  have hVE : ratSq (V + E) = ratSq V + 2 * (V * E) + ratSq E := by unfold ratSq; grind
  grind

/-- Wide `f64Sqrt` upper bound covering `0 ≤ x ≤ pow2Z 1020` (for `t_hi_sq` / `x2 ≤ pow2Z 940`). -/
public theorem f64Sqrt_le_of_le_ratSq_wide {x : BitVec 64} {s : Rat}
    (hxF : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x)
    (hxLe : f64ValRat x ≤ pow2Z 1020) (hsNN : 0 ≤ s) (hle : f64ValRat x ≤ ratSq s) :
    f64IsFinite (f64Sqrt x) = true ∧ 0 ≤ f64ValRat (f64Sqrt x) ∧
    f64ValRat (f64Sqrt x) ≤ (1 + 4 * u64) * s + 4 * eta64 := by
  have ⟨_, hrFin⟩ := fsqrt_finite_of_nonneg hxF hxNN
  have ⟨hrNN, hdnSq, _⟩ := sqrt_bracket_rat hxF hxNN hrFin
  refine ⟨hrFin, hrNN, ?_⟩
  by_cases hr0 : f64ValRat (f64Sqrt x) = 0
  · rw [hr0]
    have h1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64) hsNN
    have := eta64_pos; grind
  · have hrPos : 0 < f64ValRat (f64Sqrt x) := by grind
    have hsFalse : f64Sign (f64Sqrt x) = false := by
      cases hs : f64Sign (f64Sqrt x)
      · rfl
      · unfold f64ValRat at hrPos; simp [hs] at hrPos
        have := f64MagRat_nonneg (f64Sqrt x); grind
    have hrNe0 : f64Sqrt x ≠ 0#64 := fun h => by rw [h, f64ValRat_zero] at hrPos; grind
    have hdnEq := f64ValRat_nextDn_pos hsFalse hrFin hrNe0
    have hdnF0 : f64IsFinite (f64NextDn (f64Sqrt x)) = true := by
      have h1 := f64IsFinite_iff_exp_lt (f64Sqrt x) |>.mp hrFin
      have hnn := isFloatNaN_of_f64IsFinite_true hrFin
      have hdn := ivNextDn_eq_f64NextDn (f64Sqrt x) hnn
      have hde := f64_toNat_decomp (f64Sqrt x)
      simp only [hsFalse, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hde
      have hmlt := f64Mant_lt (f64Sqrt x)
      have h2047 : 2047 * 2 ^ 52 < 2 ^ 63 := by decide
      have hposN : 0 < (f64Sqrt x).toNat := by
        cases h : (f64Sqrt x).toNat with
        | succ _ => exact Nat.succ_pos _
        | zero => exact absurd (BitVec.eq_of_toNat_eq (h.trans rfl)) hrNe0
      have hnotNan : ¬(0x7FF0000000000000#64 < ((f64Sqrt x) &&& 0x7FFFFFFFFFFFFFFF#64)) := by
        intro h; rw [(f64IsNaN_iff _).mpr h] at hnn; cases hnn
      have hnotNinf : (f64Sqrt x == 0xFFF0000000000000#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at hrFin; simp [f64IsFinite] at hrFin
      have hnotZ : (((f64Sqrt x) &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq
        have h1' : ((f64Sqrt x) &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 0 := by rw [heq]; rfl
        rw [f64AbsBits_toNat] at h1'; exact hrNe0 (BitVec.eq_of_toNat_eq (by omega))
      have hs0 : (((f64Sqrt x) &&& 0x8000000000000000#64) == 0#64) = true := beq_iff_eq.mpr (by
        by_cases hne : ((f64Sqrt x) &&& 0x8000000000000000#64) ≠ 0#64
        · have := (f64Sign_iff_mask (f64Sqrt x)).mpr hne; rw [this] at hsFalse; cases hsFalse
        · exact Classical.not_not.mp hne)
      have hdnSub : f64NextDn (f64Sqrt x) = f64Sqrt x - 1#64 := by
        rw [← hdn]; unfold ivNextDn; dsimp only
        simp only [hnotNan, hnotNinf, hnotZ, hs0, Bool.false_eq_true, ↓reduceIte]
      have hsub : (f64Sqrt x - 1#64).toNat = (f64Sqrt x).toNat - 1 := by
        have := (f64Sqrt x).isLt; rw [BitVec.toNat_sub]; simp; omega
      have hde' := f64_toNat_decomp (f64Sqrt x - 1#64)
      have hs' : f64Sign (f64Sqrt x - 1#64) = false := Bool.eq_false_iff.mpr fun h => by
        rw [f64Sign_iff_ge, hsub] at h; omega
      simp only [hs', Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hsub] at hde'
      rw [hdnSub, f64IsFinite_iff_exp_lt]; have := f64Mant_lt (f64Sqrt x - 1#64); omega
    have hdnNN0 : 0 ≤ f64ValRat (f64NextDn (f64Sqrt x)) := by
      cases hs' : f64Sign (f64NextDn (f64Sqrt x))
      · unfold f64ValRat; simp [hs', f64MagRat_nonneg]
      · exfalso
        -- Impossible since `f64Sqrt x > 0`
        have hnn := isFloatNaN_of_f64IsFinite_true hrFin
        have hdn := ivNextDn_eq_f64NextDn (f64Sqrt x) hnn
        have hnotNan : ¬(0x7FF0000000000000#64 < ((f64Sqrt x) &&& 0x7FFFFFFFFFFFFFFF#64)) := by
          intro h; rw [(f64IsNaN_iff _).mpr h] at hnn; cases hnn
        have hnotNinf : (f64Sqrt x == 0xFFF0000000000000#64) = false := by
          simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at hrFin; simp [f64IsFinite] at hrFin
        have hde := f64_toNat_decomp (f64Sqrt x)
        simp only [hsFalse, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hde
        have h1 := (f64IsFinite_iff_exp_lt _).mp hrFin; have hmlt := f64Mant_lt (f64Sqrt x)
        have h2047 : 2047 * 2 ^ 52 < 2 ^ 63 := by decide
        have hposN : 0 < (f64Sqrt x).toNat := by
          cases h : (f64Sqrt x).toNat with
          | succ _ => exact Nat.succ_pos _
          | zero => exact absurd (BitVec.eq_of_toNat_eq (h.trans rfl)) hrNe0
        have hnotZ : (((f64Sqrt x) &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = false := by
          simp only [beq_eq_false_iff_ne]; intro heq
          have h1' : ((f64Sqrt x) &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 0 := by rw [heq]; rfl
          rw [f64AbsBits_toNat] at h1'; exact hrNe0 (BitVec.eq_of_toNat_eq (by omega))
        have hs0 : (((f64Sqrt x) &&& 0x8000000000000000#64) == 0#64) = true := beq_iff_eq.mpr (by
          by_cases hne : ((f64Sqrt x) &&& 0x8000000000000000#64) ≠ 0#64
          · have := (f64Sign_iff_mask (f64Sqrt x)).mpr hne; rw [this] at hsFalse; cases hsFalse
          · exact Classical.not_not.mp hne)
        have hdnSub : f64NextDn (f64Sqrt x) = f64Sqrt x - 1#64 := by
          rw [← hdn]; unfold ivNextDn; dsimp only
          simp only [hnotNan, hnotNinf, hnotZ, hs0, Bool.false_eq_true, ↓reduceIte]
        rw [hdnSub, f64Sign_iff_ge] at hs'
        have hsub : (f64Sqrt x - 1#64).toNat = (f64Sqrt x).toNat - 1 := by
          have := (f64Sqrt x).isLt; rw [BitVec.toNat_sub]; simp; omega
        omega
    have hrLt950 : (f64ValRat (f64Sqrt x)).abs < pow2Z 950 := by
      rw [rat_abs_of_nn hrNN]
      by_cases hge : pow2Z 950 ≤ f64ValRat (f64Sqrt x)
      · exfalso
        have hulp := f64UlpRat_le_two_u64_mag (f64Sqrt x)
        have hmagEq : f64MagRat (f64Sqrt x) = f64ValRat (f64Sqrt x) := by
          unfold f64ValRat; simp [hsFalse]
        have hu14 : 2 * u64 ≤ 1 / 4 := by
          unfold u64; have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -(3 : Nat) by omega)
          rw [pow2Z_neg_eq 3 (by omega)] at h1; grind
        have heta1 : 2 * eta64 ≤ 1 := by
          unfold eta64; have h1 := pow2Z_le_of_le (show (-1075 : Int) ≤ -1 by omega)
          rw [pow2Z_neg_one] at h1; grind
        have hdnGe : pow2Z 949 ≤ f64ValRat (f64NextDn (f64Sqrt x)) := by
          have h950 : pow2Z 950 = 2 * pow2Z 949 := by rw [← pow2Z_add_one]; rfl
          have h1 := Rat.mul_le_mul_of_nonneg_right hu14 hrNN
          have h949ge : (2 : Rat) ≤ pow2Z 949 := by
            have h21 : (2 : Rat) = pow2Z (1 : Nat) := (pow2Z_nat_eq 1).symm
            rw [h21]; exact pow2Z_le_of_le (by omega)
          have hulpNN : 0 ≤ f64UlpRat (f64Sqrt x) := by
            unfold f64UlpRat; dsimp only; split <;> exact Rat.le_of_lt (pow2Z_pos _)
          rw [hmagEq] at hulp; rw [hdnEq]; split <;> grind
        have hsqGe : pow2Z 1898 ≤ ratSq (f64ValRat (f64NextDn (f64Sqrt x))) := by
          have h1 := rat_sq_le_sq_of_abs_le (a := pow2Z 949)
            (b := f64ValRat (f64NextDn (f64Sqrt x)))
            (by rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos 949)), rat_abs_of_nn hdnNN0]
                exact hdnGe)
          have h2 : ratSq (pow2Z 949) = pow2Z 1898 := by unfold ratSq; rw [← pow2Z_add]; rfl
          rwa [h2] at h1
        have hsqLe := hdnSq hdnF0 hdnNN0
        have hlt := pow2Z_lt_of_lt_z (show (1020 : Int) < 1898 by omega)
        grind
      · grind
    have ⟨hdnFin, hdnGe⟩ := f64ValRat_nextDn_ge hrFin hrLt950
    rw [rat_abs_of_nn hrNN] at hdnGe
    have hdnLeS : f64ValRat (f64NextDn (f64Sqrt x)) ≤ s :=
      rat_le_of_sq_le hdnNN0 hsNN (Rat.le_trans (hdnSq hdnFin hdnNN0) hle)
    have huHalf : 2 * u64 ≤ 1 / 2 := by
      unfold u64; have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -(2 : Nat) by omega)
      rw [pow2Z_neg_eq 2 (by omega)] at h1; grind
    have hden : 0 < 1 - 2 * u64 := by grind
    have hinv : 1 / (1 - 2 * u64) ≤ 1 + 4 * u64 := by
      rw [rat_div_le_iff hden]
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 * u64) (by grind : 0 ≤ 1 - 4 * u64)
      grind
    have hmul1 := Rat.mul_le_mul_of_nonneg_left
      (by grind : (1 - 2 * u64) * f64ValRat (f64Sqrt x) ≤ s + 2 * eta64)
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hden)
    have hL : 1 / (1 - 2 * u64) * ((1 - 2 * u64) * f64ValRat (f64Sqrt x)) =
        f64ValRat (f64Sqrt x) := by
      have : 1 - 2 * u64 ≠ 0 := by grind
      grind
    rw [hL] at hmul1
    have hmul2 := Rat.mul_le_mul_of_nonneg_right hinv
      (by have := eta64_pos; grind : 0 ≤ s + 2 * eta64)
    have h4e : (1 + 4 * u64) * (2 * eta64) ≤ 4 * eta64 := by
      have := Rat.mul_le_mul_of_nonneg_right (show 1 + 4 * u64 ≤ 2 by grind)
        (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
      grind
    grind

/-- Wide `f64Sqrt` lower bound covering `0 ≤ x ≤ pow2Z 1020`. -/
public theorem le_f64Sqrt_of_ratSq_le_wide {x : BitVec 64} {s : Rat}
    (hxF : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x)
    (hxLe : f64ValRat x ≤ pow2Z 1020) (hsNN : 0 ≤ s) (hle : ratSq s ≤ f64ValRat x) :
    f64IsFinite (f64Sqrt x) = true ∧ 0 ≤ f64ValRat (f64Sqrt x) ∧
    s ≤ (1 + 2 * u64) * f64ValRat (f64Sqrt x) + 2 * eta64 := by
  have ⟨hrFin, hrNN, hrBd⟩ := f64Sqrt_le_of_le_ratSq_wide hxF hxNN hxLe (s := pow2Z 510)
    (Rat.le_of_lt (pow2Z_pos 510))
    (by have hsq : ratSq (pow2Z 510) = pow2Z 1020 := by unfold ratSq; rw [← pow2Z_add]; rfl
        rwa [hsq])
  have hrLt950 : (f64ValRat (f64Sqrt x)).abs < pow2Z 950 := by
    rw [rat_abs_of_nn hrNN]
    have hu : 4 * u64 ≤ 1 := by
      unfold u64; have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -(2 : Nat) by omega)
      rw [pow2Z_neg_eq 2 (by omega)] at h1; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right (show 1 + 4 * u64 ≤ 2 by grind)
      (Rat.le_of_lt (pow2Z_pos 510))
    have h2 : 4 * eta64 ≤ pow2Z 510 := by
      unfold eta64; have := pow2Z_le_of_le (show (-1075 : Int) ≤ 508 by omega)
      have h510 : 4 * pow2Z 508 = pow2Z 510 := by
        rw [show (510 : Int) = 508 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
      grind
    have h512 : 4 * pow2Z 510 = pow2Z 512 := by
      rw [show (512 : Int) = 510 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
    have hlt := pow2Z_lt_of_lt_z (show (512 : Int) < 950 by omega)
    have := pow2Z_pos 510; grind
  have ⟨hupFin, hupLe⟩ := f64ValRat_nextUp_le hrFin hrLt950
  have ⟨_, _, hupSq⟩ := sqrt_bracket_rat hxF hxNN hrFin
  have hupNN : 0 ≤ f64ValRat (f64NextUp (f64Sqrt x)) :=
    Rat.le_trans hrNN (Rat.le_of_lt (f64ValRat_lt_nextUp hrFin hupFin))
  have hsLeUp : s ≤ f64ValRat (f64NextUp (f64Sqrt x)) :=
    rat_le_of_sq_le hsNN hupNN (Rat.le_trans hle (hupSq hupFin))
  rw [rat_abs_of_nn hrNN] at hupLe
  exact ⟨hrFin, hrNN, by grind⟩

private theorem ratPow_one_add_u64_le {k : Nat} (hk : k ≤ bwenMaxDim + 1) :
    ratPow (1 + u64) k ≤ 1 + (3 / 2) * (k : Rat) * u64 := by
  induction k with
  | zero => rw [ratPow_zero]; grind
  | succ k ih =>
    have hle := ih (by omega)
    rw [ratPow_succ]
    have hmul := Rat.mul_le_mul_of_nonneg_left hle (by have := u64_pos; grind : 0 ≤ 1 + u64)
    have hku : (k : Rat) * u64 ≤ 1 / 4 := by
      have hk20 : (k : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z (by omega)
      have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt u64_pos)
        hk20 u64_le_pow2Z_z (c := -33) (by omega)
      have h2 := pow2Z_le_of_le (show (-33 : Int) ≤ -(2 : Nat) by omega)
      rw [pow2Z_neg_eq 2 (by omega)] at h2; grind
    have hku2 : (3 / 2) * (k : Rat) * u64 * u64 ≤ (1 / 2) * u64 := by
      have h1 := Rat.mul_le_mul_of_nonneg_right hku (Rat.le_of_lt u64_pos)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt u64_pos)
      have := u64_pos; grind
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
    rw [hcast]; grind

private theorem ratPow_one_sub_u64_ge (k : Nat) :
    1 - (k : Rat) * u64 ≤ ratPow (1 - u64) k := by
  induction k with
  | zero => rw [ratPow_zero]; grind
  | succ k ih =>
    rw [ratPow_succ]
    have h1mu : 0 ≤ 1 - u64 := by have := u64_le_half_z; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left ih h1mu
    have hnn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt u64_pos))
      (Rat.le_of_lt u64_pos)
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
    rw [hcast]; grind

/-- Single step of `acc = acc + v * v` preserving two-sided exact sum-of-squares bracket. -/
public theorem sgl_sumSq_step_pure {acc v : BitVec 64} {S : Rat} {k : Nat}
    (hk : k < bwenMaxDim) (haccF : f64IsFinite acc = true) (haccNN : 0 ≤ f64ValRat acc)
    (hvF : f64IsFinite v = true) (hvBd : (f64ValRat v).abs ≤ pow2Z 460)
    (hSnn : 0 ≤ S) (hSbd : S ≤ (k : Rat) * pow2Z 920)
    (hLo : ratPow (1 - u64) (k + 1) * S - (k : Rat) * eta64 ≤ f64ValRat acc)
    (hHi : f64ValRat acc ≤ ratPow (1 + u64) (k + 1) * S + (k : Rat) * (2 * eta64)) :
    let sq := f64Mul v v
    let acc' := f64Add acc sq
    let S' := S + ratSq (f64ValRat v)
    (UnpackedFloat.mul .binary64 (unpackFloat .d v) (unpackFloat .d v)).isNaN = false ∧
    f64IsFinite sq = true ∧ 0 ≤ f64ValRat sq ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d acc) (unpackFloat .d sq)).isNaN = false ∧
    f64IsFinite acc' = true ∧ 0 ≤ f64ValRat acc' ∧
    0 ≤ S' ∧ S' ≤ ((k + 1 : Nat) : Rat) * pow2Z 920 ∧
    ratPow (1 - u64) (k + 2) * S' - ((k + 1 : Nat) : Rat) * eta64 ≤ f64ValRat acc' ∧
    f64ValRat acc' ≤ ratPow (1 + u64) (k + 2) * S' + ((k + 1 : Nat) : Rat) * (2 * eta64) := by
  intro sq acc' S'
  have ⟨hsqNN, hsqNO⟩ := fmul_nearestOrOverflow hvF hvF
  have hvSqLe : ratSq (f64ValRat v) ≤ pow2Z 920 := by
    have h1 := rat_sq_le_sq_of_abs_le (a := f64ValRat v) (b := pow2Z 460)
      (by rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos 460))]; exact hvBd)
    have h2 : ratSq (pow2Z 460) = pow2Z 920 := by unfold ratSq; rw [← pow2Z_add]; rfl
    rwa [h2] at h1
  have hsqF : f64IsFinite sq = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hsqNO ?_
    rw [show (f64ValRat v * f64ValRat v) = ratSq (f64ValRat v) from rfl,
      rat_abs_of_nn (ratSq_nonneg _)]
    exact pow2Z_le_lt_maxFinP_wide hvSqLe (by omega)
  have hsqMix := fmul_mixedRnErr hvF hvF hsqF
  unfold MixedRnErr at hsqMix
  rw [show f64ValRat v * f64ValRat v = ratSq (f64ValRat v) from rfl,
    rat_abs_of_nn (ratSq_nonneg _)] at hsqMix
  have hsqValNN : 0 ≤ f64ValRat sq := by
    have hnear := fmul_isNearestF64 hvF hvF hsqF
    have h0le := hnear.2 0#64 f64IsFinite_zero
    rw [f64ValRat_zero] at h0le
    have hp : 0 ≤ f64ValRat v * f64ValRat v := ratSq_nonneg _
    rw [rat_abs_eq (0 - _), rat_abs_eq (f64ValRat sq - _)] at h0le
    split at h0le <;> split at h0le <;> grind
  have hpowHi : ratPow (1 + u64) (k + 1) ≤ 2 := by
    have h1 := ratPow_one_add_u64_le (k := k + 1) (by omega)
    have hk20 := dim_le_pow2Z20_z (m := k + 1) (by omega)
    have h2 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := k + 1)) (Rat.le_of_lt u64_pos)
      hk20 u64_le_pow2Z_z (c := -33) (by omega)
    have h3 := pow2Z_le_of_le (show (-33 : Int) ≤ -(2 : Nat) by omega)
    rw [pow2Z_neg_eq 2 (by omega)] at h3; grind
  have hS'Le : S' ≤ ((k + 1 : Nat) : Rat) * pow2Z 920 := by
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
    dsimp only [S']; rw [hcast]; grind
  have haccLe : f64ValRat acc ≤ pow2Z 942 := by
    have hk20 := dim_le_pow2Z20_z (m := k) (by omega)
    have hS940 : S ≤ pow2Z 940 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hk20 (Rat.le_of_lt (pow2Z_pos 920))
      rw [← pow2Z_add] at hm; exact Rat.le_trans hSbd hm
    have h1 := Rat.mul_le_mul_of_nonneg_right hpowHi hSnn
    have h2 := Rat.mul_le_mul_of_nonneg_left hS940 (by decide : (0 : Rat) ≤ 2)
    have h2_941 : 2 * pow2Z 940 = pow2Z 941 := by rw [← pow2Z_add_one]; rfl
    have hke : (k : Rat) * (2 * eta64) ≤ pow2Z 941 := by
      have ha := pow2Z_mul_le_z (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt eta64_pos)
        hk20 eta64_le_pow2Z_z (c := -1055) (by omega)
      have hb := pow2Z_le_of_le (show (-1055 : Int) ≤ 940 by omega)
      have hc : 2 * pow2Z 940 = pow2Z 941 := by rw [← pow2Z_add_one]; rfl
      grind
    have h942 : 2 * pow2Z 941 = pow2Z 942 := by rw [← pow2Z_add_one]; rfl
    grind
  have hsqLe922 : f64ValRat sq ≤ pow2Z 922 := by
    rw [rat_abs_le_iff] at hsqMix
    have h1 : (1 + u64) * ratSq (f64ValRat v) ≤ 2 * pow2Z 920 := by
      have := rat_mul_le_mul_nn (by have := u64_pos; grind : 0 ≤ 1 + u64) (ratSq_nonneg _)
        (by have := u64_le_half_z; grind : 1 + u64 ≤ 2) hvSqLe; grind
    have h2 : 2 * pow2Z 920 = pow2Z 921 := by rw [← pow2Z_add_one]; rfl
    have h3 : eta64 ≤ pow2Z 921 := Rat.le_trans eta64_le_pow2Z_z (pow2Z_le_of_le (by omega))
    have h4 : 2 * pow2Z 921 = pow2Z 922 := by rw [← pow2Z_add_one]; rfl
    grind
  have ⟨haddNN, haddNO⟩ := fadd_nearestOrOverflow haccF hsqF
  have hacc'F : f64IsFinite acc' = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haddNO ?_
    rw [rat_abs_of_nn (by grind : 0 ≤ f64ValRat acc + f64ValRat sq)]
    exact pow2Z_le_lt_maxFinP_wide
      (Rat.le_trans (by grind : f64ValRat acc + f64ValRat sq ≤ pow2Z 942 + pow2Z 922)
        (pow2Z_sum_le_z (Rat.le_refl : pow2Z 942 ≤ pow2Z 942)
          (Rat.le_refl : pow2Z 922 ≤ pow2Z 922) (k := 942) (c := 943)
          (by omega) (by omega) (by omega))) (by omega)
  have haddRel := fadd_exact_subnormal_relErr haccF hsqF hacc'F
  rw [rat_abs_of_nn (by grind : 0 ≤ f64ValRat acc + f64ValRat sq), rat_abs_le_iff] at haddRel
  have h1mu : 0 ≤ 1 - u64 := by have := u64_le_half_z; grind
  have h1pu : 0 ≤ 1 + u64 := by have := u64_pos; grind
  have hacc'NN : 0 ≤ f64ValRat acc' := by
    have := Rat.mul_nonneg h1mu (by grind : 0 ≤ f64ValRat acc + f64ValRat sq); grind
  have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
  have hLo' : ratPow (1 - u64) (k + 2) * S' - ((k + 1 : Nat) : Rat) * eta64 ≤ f64ValRat acc' := by
    rw [rat_abs_le_iff] at hsqMix
    have hsqLo : (1 - u64) * ratSq (f64ValRat v) - eta64 ≤ f64ValRat sq := by grind
    have hpowLe : ratPow (1 - u64) (k + 1) ≤ 1 - u64 := by
      rw [ratPow_succ]
      have hle1 := ratPow_le_one h1mu (by have := u64_pos; grind : 1 - u64 ≤ 1) k
      have := Rat.mul_le_mul_of_nonneg_left hle1 h1mu; grind
    have hsqLo2 : ratPow (1 - u64) (k + 1) * ratSq (f64ValRat v) - eta64 ≤ f64ValRat sq := by
      have := Rat.mul_le_mul_of_nonneg_right hpowLe (ratSq_nonneg (f64ValRat v)); grind
    have hsumLo : ratPow (1 - u64) (k + 1) * S' - ((k + 1 : Nat) : Rat) * eta64 ≤
        f64ValRat acc + f64ValRat sq := by dsimp only [S']; rw [hcast]; grind
    have hm := Rat.mul_le_mul_of_nonneg_left hsumLo h1mu
    have he1 : (1 - u64) * (ratPow (1 - u64) (k + 1) * S' - ((k + 1 : Nat) : Rat) * eta64) =
        ratPow (1 - u64) (k + 2) * S' - (1 - u64) * (((k + 1 : Nat) : Rat) * eta64) := by
      have hps := ratPow_succ (1 - u64) (k + 1); grind
    have he2 : (1 - u64) * (((k + 1 : Nat) : Rat) * eta64) ≤ ((k + 1 : Nat) : Rat) * eta64 := by
      have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := k + 1))
        (Rat.le_of_lt eta64_pos)) (Rat.le_of_lt u64_pos); grind
    rw [he1] at hm; grind
  have hHi' : f64ValRat acc' ≤ ratPow (1 + u64) (k + 2) * S' +
      ((k + 1 : Nat) : Rat) * (2 * eta64) := by
    rw [rat_abs_le_iff] at hsqMix
    have hpowGe : 1 + u64 ≤ ratPow (1 + u64) (k + 1) := by
      rw [ratPow_succ]
      have hge1 := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.zero_le k)
      rw [ratPow_zero] at hge1
      have := Rat.mul_le_mul_of_nonneg_left hge1 h1pu; grind
    have hsqHi2 : f64ValRat sq ≤ ratPow (1 + u64) (k + 1) * ratSq (f64ValRat v) + eta64 := by
      have := Rat.mul_le_mul_of_nonneg_right hpowGe (ratSq_nonneg (f64ValRat v)); grind
    have hsumHi : f64ValRat acc + f64ValRat sq ≤
        ratPow (1 + u64) (k + 1) * S' + (k : Rat) * (2 * eta64) + eta64 := by
      dsimp only [S']; grind
    have hm := Rat.mul_le_mul_of_nonneg_left hsumHi h1pu
    have he1 : (1 + u64) * (ratPow (1 + u64) (k + 1) * S' + (k : Rat) * (2 * eta64) + eta64) =
        ratPow (1 + u64) (k + 2) * S' + (1 + u64) * ((k : Rat) * (2 * eta64) + eta64) := by
      have hps := ratPow_succ (1 + u64) (k + 1); grind
    have hku : u64 * (2 * (k : Rat) + 1) ≤ 1 := by
      have hk20 := dim_le_pow2Z20_z (m := k) (by omega)
      have h2k1 : 2 * (k : Rat) + 1 ≤ pow2Z 22 := by
        have h1 := pow2Z_two_mul_le_z hk20 (c := 21) (by omega)
        have h2 : (1 : Rat) ≤ pow2Z 21 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have h3 := pow2Z_sum_le_z h1 h2 (k := 21) (c := 22) (by omega) (by omega) (by omega); grind
      have h3 := pow2Z_mul_le_z (Rat.le_of_lt u64_pos)
        (by have := Rat.natCast_nonneg (a := k); grind : 0 ≤ 2 * (k : Rat) + 1)
        u64_le_pow2Z_z h2k1 (c := -31) (by omega)
      exact Rat.le_trans h3 (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega))
    have he2 : (1 + u64) * ((k : Rat) * (2 * eta64) + eta64) ≤
        ((k + 1 : Nat) : Rat) * (2 * eta64) := by
      have hmulE := Rat.mul_le_mul_of_nonneg_right hku (Rat.le_of_lt eta64_pos)
      rw [hcast]; grind
    rw [he1] at hm; grind
  exact ⟨hsqNN, hsqF, hsqValNN, haddNN, hacc'F, hacc'NN,
    by dsimp only [S']; have := ratSq_nonneg (f64ValRat v); grind, hS'Le, hLo', hHi'⟩

/-- Two-sided `f64Sqrt` sum-of-squares bounds for `2 ≤ p ≤ bwenMaxDim` (`sz = g1 - g0 ≤ p`).
Provides BOTH general (`+ pow2Z (-520)`) and No-Square-Root-Of-Eta (`≥ pow2Z (-450)`) bounds! -/
public theorem sgl_sqrt_sumSq_bounds {p g0 g1 : Nat} (hp2 : 2 ≤ p) (hpM : p ≤ bwenMaxDim)
    (hg01 : g0 ≤ g1) (hg1p : g1 ≤ p)
    {acc : BitVec 64} {u v : RVec p} {e : Rat}
    (haccF : f64IsFinite acc = true) (haccNN : 0 ≤ f64ValRat acc)
    (haccLe : f64ValRat acc ≤ pow2Z 1020) (heNN : 0 ≤ e)
    (herr : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → (v j - u j).abs ≤ e)
    (hLo : ratPow (1 - u64) (g1 - g0 + 1) * rangeSum g0 g1 (fun j => ratSq (v j)) -
        ((g1 - g0 : Nat) : Rat) * eta64 ≤ f64ValRat acc)
    (hHi : f64ValRat acc ≤ ratPow (1 + u64) (g1 - g0 + 1) *
        rangeSum g0 g1 (fun j => ratSq (v j)) + ((g1 - g0 : Nat) : Rat) * (2 * eta64)) :
    let r := f64ValRat (f64Sqrt acc)
    let sz : Rat := ((g1 - g0 : Nat) : Rat)
    f64IsFinite (f64Sqrt acc) = true ∧ 0 ≤ r ∧
    (∀ U : Rat, 0 ≤ U → rangeSum g0 g1 (fun j => ratSq (u j)) ≤ ratSq U →
      r ≤ (1 + 4 * (p : Rat) * u64) * (U + sz * e) + pow2Z (-520) ∧
      (pow2Z (-450) ≤ U + sz * e → r ≤ (1 + 6 * (p : Rat) * u64) * (U + sz * e))) ∧
    (∀ L : Rat, 0 ≤ L → ratSq L ≤ rangeSum g0 g1 (fun j => ratSq (u j)) →
      L ≤ (1 + 4 * (p : Rat) * u64) * r + sz * e + pow2Z (-520) ∧
      (pow2Z (-450) ≤ r → L ≤ (1 + 6 * (p : Rat) * u64) * r + sz * e)) := by
  intro r sz
  have hszLeP : g1 - g0 ≤ p := by omega
  have hp20 := dim_le_pow2Z20_z hpM
  have hpGe2 : (2 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp2
  have hpu : (p : Rat) * u64 ≤ pow2Z (-33) :=
    pow2Z_mul_le_z (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos) hp20 u64_le_pow2Z_z
      (c := -33) (by omega)
  have h2pe : ((g1 - g0 : Nat) : Rat) * (2 * eta64) ≤ pow2Z (-1054) := by
    have hsz20 : sz ≤ pow2Z 20 := dim_le_pow2Z20_z (by omega)
    have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := g1 - g0)) (Rat.le_of_lt eta64_pos)
      hsz20 eta64_le_pow2Z_z (c := -1055) (by omega)
    have h2 := pow2Z_two_mul_le_z h1 (c := -1054) (by omega); grind
  have h527sq : pow2Z (-1054) = ratSq (pow2Z (-527)) := by
    unfold ratSq; rw [← pow2Z_add]; rfl
  have h1054_le_sq : ∀ x : Rat, pow2Z (-450) ≤ x → pow2Z (-1054) ≤ u64 * ratSq x := by
    intro x hx
    have hxSq : pow2Z (-900) ≤ ratSq x := by
      have h1 := rat_sq_le_sq_of_abs_le (a := pow2Z (-450)) (b := x)
        (by rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos (-450))),
              rat_abs_of_nn (Rat.le_trans (Rat.le_of_lt (pow2Z_pos (-450))) hx)]; exact hx)
      have h2 : ratSq (pow2Z (-450)) = pow2Z (-900) := by unfold ratSq; rw [← pow2Z_add]; rfl
      rwa [h2] at h1
    have h1 := Rat.mul_le_mul_of_nonneg_left hxSq (Rat.le_of_lt u64_pos)
    have h2 : u64 * pow2Z (-900) = pow2Z (-953) := by unfold u64; rw [← pow2Z_add]; rfl
    have h3 := pow2Z_le_of_le (show (-1054 : Int) ≤ -953 by omega)
    grind
  have hszSqE : rangeSum g0 g1 (fun j => ratSq (v j - u j)) ≤ ratSq (sz * e) := by
    have h1 : rangeSum g0 g1 (fun j => ratSq (v j - u j)) ≤
        rangeSum g0 g1 (fun _ => ratSq e) :=
      rangeSum_le fun j h0 h1 => rat_sq_le_sq_of_abs_le
        (by rw [rat_abs_of_nn heNN]; exact herr j h0 h1)
    have hconst : rangeSum g0 g1 (fun _ : Fin p => ratSq e) = sz * ratSq e := by
      have h2 := finSum_slice_eq_rangeSum hg01 hg1p (fun _ : Fin p => ratSq e)
      rw [← h2, finSum_const]
    have hszGe1 : sz * ratSq e ≤ ratSq (sz * e) := by
      have hszNN : 0 ≤ sz := Rat.natCast_nonneg
      cases h : g1 - g0 with
      | zero => dsimp only [sz]; rw [h]; unfold ratSq; grind
      | succ k =>
        have hge1 : (1 : Rat) ≤ sz := by
          dsimp only [sz]; rw [h]; exact Rat.natCast_le_natCast.mpr (Nat.succ_pos k)
        have hsq : sz ≤ sz * sz := by
          have := Rat.mul_le_mul_of_nonneg_left hge1 hszNN; grind
        have hm := Rat.mul_le_mul_of_nonneg_right hsq (ratSq_nonneg e)
        unfold ratSq at hm ⊢; grind
    rw [hconst] at h1; exact Rat.le_trans h1 hszGe1
  have ⟨hrFin, hrNN, _⟩ := f64Sqrt_le_of_le_ratSq_wide haccF haccNN haccLe (s := pow2Z 510)
    (Rat.le_of_lt (pow2Z_pos 510))
    (by have hsq : ratSq (pow2Z 510) = pow2Z 1020 := by unfold ratSq; rw [← pow2Z_add]; rfl
        rwa [hsq])
  refine ⟨hrFin, hrNN, ?_, ?_⟩
  · -- Upper bound
    intro U hU huSq
    have hvSq : rangeSum g0 g1 (fun j => ratSq (v j)) ≤ ratSq (U + sz * e) :=
      rat_minkowski_rangeSum hg01 hg1p hU (Rat.mul_nonneg Rat.natCast_nonneg heNN) huSq hszSqE
        fun j _ _ => by
          have htri := rat_abs_add_le (u j) (v j - u j)
          rw [show u j + (v j - u j) = v j by grind] at htri; exact htri
    have hpowLe : ratPow (1 + u64) (g1 - g0 + 1) ≤ ratSq (1 + (3 / 2) * (p : Rat) * u64) := by
      have h1 := ratPow_one_add_u64_le (k := g1 - g0 + 1) (by omega)
      have hcast : ((g1 - g0 + 1 : Nat) : Rat) ≤ 2 * (p : Rat) := by
        have := Rat.natCast_le_natCast.mpr hszLeP; simp [Rat.natCast_add]; grind
      have h2 : (3 / 2) * ((g1 - g0 + 1 : Nat) : Rat) * u64 ≤ 3 * (p : Rat) * u64 := by
        have hm := Rat.mul_le_mul_of_nonneg_right hcast (Rat.le_of_lt u64_pos); grind
      have h3 : 1 + 3 * (p : Rat) * u64 ≤ ratSq (1 + (3 / 2) * (p : Rat) * u64) := by
        have := ratSq_nonneg ((3 / 2) * (p : Rat) * u64); unfold ratSq at this ⊢; grind
      grind
    have hUSeNN : 0 ≤ U + sz * e := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := g1 - g0)) heNN; grind
    have haccSq1 : f64ValRat acc ≤
        ratSq ((1 + (3 / 2) * (p : Rat) * u64) * (U + sz * e)) + pow2Z (-1054) := by
      have hvNN : 0 ≤ rangeSum g0 g1 (fun j => ratSq (v j)) :=
        rangeSum_nonneg fun j _ _ => ratSq_nonneg _
      have h1 := Rat.mul_le_mul_of_nonneg_right hpowLe hvNN
      have h2 := Rat.mul_le_mul_of_nonneg_left hvSq (ratSq_nonneg (1 + (3 / 2) * (p : Rat) * u64))
      have heq : ratSq (1 + (3 / 2) * (p : Rat) * u64) * ratSq (U + sz * e) =
          ratSq ((1 + (3 / 2) * (p : Rat) * u64) * (U + sz * e)) := by unfold ratSq; grind
      grind
    have h4uProd : (1 + 4 * u64) * (1 + (3 / 2) * (p : Rat) * u64) ≤ 1 + 4 * (p : Rat) * u64 := by
      have hpu4 : 4 * u64 * ((3 / 2) * (p : Rat) * u64) ≤ (1 / 2) * (p : Rat) * u64 := by
        have h1 : 4 * u64 * (3 / 2) ≤ 1 / 2 := by
          unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(5 : Nat) by omega)
          rw [pow2Z_neg_eq 5 (by omega)] at h; grind
        have hm := Rat.mul_le_mul_of_nonneg_right h1
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos))
        grind
      have h4le2p : 4 * u64 ≤ 2 * (p : Rat) * u64 := by
        have := Rat.mul_le_mul_of_nonneg_right hpGe2 (Rat.le_of_lt u64_pos); grind
      grind
    have h1pNN : 0 ≤ 1 + (3 / 2) * (p : Rat) * u64 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos); grind
    constructor
    · have haccSq : f64ValRat acc ≤
          ratSq ((1 + (3 / 2) * (p : Rat) * u64) * (U + sz * e) + pow2Z (-527)) := by
        rw [h527sq] at haccSq1
        have hnn := Rat.mul_nonneg (Rat.mul_nonneg h1pNN hUSeNN)
          (Rat.le_of_lt (pow2Z_pos (-527)))
        unfold ratSq at haccSq1 ⊢; grind
      have ⟨_, _, hrt⟩ := f64Sqrt_le_of_le_ratSq_wide haccF haccNN haccLe
        (by have := Rat.mul_nonneg h1pNN hUSeNN; have := pow2Z_pos (-527); grind) haccSq
      have h4uLe1 : 4 * u64 ≤ 1 := by
        unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(2 : Nat) by omega)
        rw [pow2Z_neg_eq 2 (by omega)] at h; grind
      have htail : (1 + 4 * u64) * pow2Z (-527) + 4 * eta64 ≤ pow2Z (-520) := by
        have h1 : (1 + 4 * u64) * pow2Z (-527) ≤ 2 * pow2Z (-527) :=
          Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt (pow2Z_pos (-527)))
        have h2 : 2 * pow2Z (-527) = pow2Z (-526) := by rw [← pow2Z_add_one]; rfl
        have h3 : 4 * eta64 ≤ pow2Z (-526) := by
          have := pow2Z_le_of_le (show (-1075 : Int) ≤ -528 by omega)
          have h4 : 4 * pow2Z (-528) = pow2Z (-526) := by
            rw [show (-526 : Int) = -528 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
          unfold eta64; grind
        have h4 : 2 * pow2Z (-526) = pow2Z (-525) := by rw [← pow2Z_add_one]; rfl
        have h5 := pow2Z_le_of_le (show (-525 : Int) ≤ -520 by omega); grind
      have hmain := Rat.mul_le_mul_of_nonneg_right h4uProd hUSeNN
      dsimp only [r]; grind
    · intro hBig
      have hge1 : 1 ≤ 1 + (3 / 2) * (p : Rat) * u64 := by
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos); grind
      have hxBig : pow2Z (-450) ≤ (1 + (3 / 2) * (p : Rat) * u64) * (U + sz * e) := by
        have hm := Rat.mul_le_mul_of_nonneg_right hge1 hUSeNN; grind
      have hnoEta := h1054_le_sq _ hxBig
      have haccSq : f64ValRat acc ≤
          ratSq ((1 + u64) * ((1 + (3 / 2) * (p : Rat) * u64) * (U + sz * e))) := by
        have hsq1 : (1 + u64) * ratSq ((1 + (3 / 2) * (p : Rat) * u64) * (U + sz * e)) ≤
            ratSq ((1 + u64) * ((1 + (3 / 2) * (p : Rat) * u64) * (U + sz * e))) := by
          have h1 : 1 + u64 ≤ ratSq (1 + u64) := by
            have := u64_pos; have := ratSq_nonneg u64; unfold ratSq at this ⊢; grind
          have hm := Rat.mul_le_mul_of_nonneg_right h1
            (ratSq_nonneg ((1 + (3 / 2) * (p : Rat) * u64) * (U + sz * e)))
          unfold ratSq at hm ⊢; grind
        grind
      have ⟨_, _, hrt⟩ := f64Sqrt_le_of_le_ratSq_wide haccF haccNN haccLe
        (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64)
          (Rat.mul_nonneg h1pNN hUSeNN)) haccSq
      have h4eLe : 4 * eta64 ≤ (1 / 2) * (p : Rat) * u64 * (U + sz * e) := by
        have h1 : pow2Z (-450) * u64 = pow2Z (-503) := by unfold u64; rw [← pow2Z_add]; rfl
        have h2 := Rat.mul_le_mul_of_nonneg_right hBig (Rat.le_of_lt u64_pos)
        have h3 := Rat.mul_le_mul_of_nonneg_right (show (1 : Rat) ≤ (1 / 2) * (p : Rat) by grind)
          (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hUSeNN)
        have h4 : 4 * eta64 ≤ pow2Z (-503) := by
          unfold eta64; have := pow2Z_le_of_le (show (-1075 : Int) ≤ -505 by omega)
          have h5 : 4 * pow2Z (-505) = pow2Z (-503) := by
            rw [show (-503 : Int) = -505 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
          grind
        grind
      have hprod : (1 + 4 * u64) * (1 + u64) * (1 + (3 / 2) * (p : Rat) * u64) ≤
          1 + (11 / 2) * (p : Rat) * u64 := by
        have h1 : (1 + 4 * u64) * (1 + u64) ≤ 1 + 6 * u64 := by
          have h4u : 4 * u64 ≤ 1 := by
            unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(2 : Nat) by omega)
            rw [pow2Z_neg_eq 2 (by omega)] at h; grind
          have := Rat.mul_le_mul_of_nonneg_right h4u (Rat.le_of_lt u64_pos); grind
        have h2 : 6 * u64 ≤ 3 * (p : Rat) * u64 := by
          have := Rat.mul_le_mul_of_nonneg_right hpGe2 (Rat.le_of_lt u64_pos); grind
        have h3 : 6 * u64 * ((3 / 2) * (p : Rat) * u64) ≤ (p : Rat) * u64 := by
          have ha : 6 * u64 * (3 / 2) ≤ 1 := by
            unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(4 : Nat) by omega)
            rw [pow2Z_neg_eq 4 (by omega)] at h; grind
          have hm := Rat.mul_le_mul_of_nonneg_right ha
            (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos)); grind
        have hm := Rat.mul_le_mul_of_nonneg_right h1 h1pNN
        grind
      have hmain := Rat.mul_le_mul_of_nonneg_right hprod hUSeNN
      dsimp only [r]; grind
  · -- Lower bound
    intro L hL hlSq
    have hpowGe : 1 - 2 * (p : Rat) * u64 ≤ ratPow (1 - u64) (g1 - g0 + 1) := by
      have h1 := ratPow_one_sub_u64_ge (g1 - g0 + 1)
      have hcast : ((g1 - g0 + 1 : Nat) : Rat) ≤ 2 * (p : Rat) := by
        have := Rat.natCast_le_natCast.mpr hszLeP; simp [Rat.natCast_add]; grind
      have hm := Rat.mul_le_mul_of_nonneg_right hcast (Rat.le_of_lt u64_pos); grind
    have h2pu : 2 * (p : Rat) * u64 ≤ 1 / 4 := by
      have h1 := pow2Z_le_of_le (show (-33 : Int) ≤ -(3 : Nat) by omega)
      rw [pow2Z_neg_eq 3 (by omega)] at h1; grind
    have h1pNN : 0 ≤ 1 + (3 / 2) * (p : Rat) * u64 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos); grind
    have hdenPos : 0 < 1 - 2 * (p : Rat) * u64 := by grind
    have hinvLe : 1 / (1 - 2 * (p : Rat) * u64) ≤ ratSq (1 + (3 / 2) * (p : Rat) * u64) := by
      have h1 : 1 / (1 - 2 * (p : Rat) * u64) ≤ 1 + 3 * (p : Rat) * u64 := by
        rw [rat_div_le_iff hdenPos]
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos))
          (by grind : 0 ≤ 1 - 6 * (p : Rat) * u64)
        grind
      have h2 : 1 + 3 * (p : Rat) * u64 ≤ ratSq (1 + (3 / 2) * (p : Rat) * u64) := by
        have := ratSq_nonneg ((3 / 2) * (p : Rat) * u64); unfold ratSq at this ⊢; grind
      grind
    have hrtLt950 : (f64ValRat (f64Sqrt acc)).abs < pow2Z 950 := by
      rw [rat_abs_of_nn hrNN]
      have h1 := Rat.mul_le_mul_of_nonneg_right
        (by have := u64_le_half_z; grind : 1 + 4 * u64 ≤ 3) (Rat.le_of_lt (pow2Z_pos 510))
      have h2 : 4 * eta64 ≤ pow2Z 510 := by
        unfold eta64; have := pow2Z_le_of_le (show (-1075 : Int) ≤ 508 by omega)
        have h510 : 4 * pow2Z 508 = pow2Z 510 := by
          rw [show (510 : Int) = 508 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
        grind
      have h512 : 4 * pow2Z 510 = pow2Z 512 := by
        rw [show (512 : Int) = 510 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
      have hlt := pow2Z_lt_of_lt_z (show (512 : Int) < 950 by omega)
      have := pow2Z_pos 510; grind
    have ⟨hupFin, hupLe⟩ := f64ValRat_nextUp_le hrFin hrtLt950
    have ⟨_, _, hupSq⟩ := sqrt_bracket_rat haccF haccNN hrFin
    have hupNN : 0 ≤ f64ValRat (f64NextUp (f64Sqrt acc)) :=
      Rat.le_trans hrNN (Rat.le_of_lt (f64ValRat_lt_nextUp hrFin hupFin))
    rw [rat_abs_of_nn hrNN] at hupLe
    have hsumV_le1 : rangeSum g0 g1 (fun j => ratSq (v j)) ≤
        ratSq (1 + (3 / 2) * (p : Rat) * u64) *
          (ratSq (f64ValRat (f64NextUp (f64Sqrt acc))) + pow2Z (-1054)) := by
      have h1 : (1 - 2 * (p : Rat) * u64) * rangeSum g0 g1 (fun j => ratSq (v j)) ≤
          ratSq (f64ValRat (f64NextUp (f64Sqrt acc))) + pow2Z (-1054) := by
        have hvNN : 0 ≤ rangeSum g0 g1 (fun j => ratSq (v j)) :=
          rangeSum_nonneg fun j _ _ => ratSq_nonneg _
        have hm := Rat.mul_le_mul_of_nonneg_right hpowGe hvNN
        have ha := hupSq hupFin
        have he1 : ((g1 - g0 : Nat) : Rat) * eta64 ≤ pow2Z (-1054) := by
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := g1 - g0)) (Rat.le_of_lt eta64_pos); grind
        grind
      have hm1 := Rat.mul_le_mul_of_nonneg_left h1
        (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hdenPos)
      have hL : 1 / (1 - 2 * (p : Rat) * u64) *
            ((1 - 2 * (p : Rat) * u64) * rangeSum g0 g1 (fun j => ratSq (v j))) =
          rangeSum g0 g1 (fun j => ratSq (v j)) := by
        have : 1 - 2 * (p : Rat) * u64 ≠ 0 := by grind
        grind
      rw [hL] at hm1
      have hsumNN : 0 ≤ ratSq (f64ValRat (f64NextUp (f64Sqrt acc))) + pow2Z (-1054) := by
        have := ratSq_nonneg (f64ValRat (f64NextUp (f64Sqrt acc)))
        have := pow2Z_pos (-1054); grind
      have hm2 := Rat.mul_le_mul_of_nonneg_right hinvLe hsumNN
      exact Rat.le_trans hm1 hm2
    have hcoeff1 : (1 + (3 / 2) * (p : Rat) * u64) * (1 + 2 * u64) ≤ 1 + 4 * (p : Rat) * u64 := by
      have h2le : 2 * u64 ≤ (p : Rat) * u64 := by
        have := Rat.mul_le_mul_of_nonneg_right hpGe2 (Rat.le_of_lt u64_pos); grind
      have h3u : (3 / 2) * (p : Rat) * u64 * (2 * u64) ≤ (p : Rat) * u64 := by
        have ha : (3 / 2) * (2 * u64) ≤ 1 := by
          unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(2 : Nat) by omega)
          rw [pow2Z_neg_eq 2 (by omega)] at h; grind
        have hm := Rat.mul_le_mul_of_nonneg_right ha
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos)); grind
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos); grind
    constructor
    · let V := (1 + (3 / 2) * (p : Rat) * u64) *
        (f64ValRat (f64NextUp (f64Sqrt acc)) + pow2Z (-527))
      have hVnn : 0 ≤ V := Rat.mul_nonneg h1pNN (by have := pow2Z_pos (-527); grind)
      have hvSq : rangeSum g0 g1 (fun j => ratSq (v j)) ≤ ratSq V := by
        have h1 : ratSq (f64ValRat (f64NextUp (f64Sqrt acc))) + pow2Z (-1054) ≤
            ratSq (f64ValRat (f64NextUp (f64Sqrt acc)) + pow2Z (-527)) := by
          rw [h527sq]
          have := Rat.mul_nonneg hupNN (Rat.le_of_lt (pow2Z_pos (-527)))
          unfold ratSq; grind
        have h2 := Rat.mul_le_mul_of_nonneg_left h1 (ratSq_nonneg (1 + (3 / 2) * (p : Rat) * u64))
        have heq : ratSq (1 + (3 / 2) * (p : Rat) * u64) *
            ratSq (f64ValRat (f64NextUp (f64Sqrt acc)) + pow2Z (-527)) = ratSq V := by
          dsimp only [V]; unfold ratSq; grind
        rw [heq] at h2; exact Rat.le_trans hsumV_le1 h2
      have huSq : rangeSum g0 g1 (fun j => ratSq (u j)) ≤ ratSq (V + sz * e) :=
        rat_minkowski_rangeSum hg01 hg1p hVnn (Rat.mul_nonneg Rat.natCast_nonneg heNN) hvSq hszSqE
          fun j _ _ => by
            have htri := rat_abs_add_le (v j) (-(v j - u j))
            rw [show v j + -(v j - u j) = u j by grind, rat_abs_neg] at htri; exact htri
      have hLle : L ≤ V + sz * e :=
        rat_le_of_sq_le hL
          (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := g1 - g0)) heNN; grind)
          (Rat.le_trans hlSq huSq)
      have hVbd : V ≤ (1 + 4 * (p : Rat) * u64) * r + pow2Z (-520) := by
        have h1 := Rat.mul_le_mul_of_nonneg_left
          (show f64ValRat (f64NextUp (f64Sqrt acc)) + pow2Z (-527) ≤
            (1 + 2 * u64) * r + (2 * eta64 + pow2Z (-527)) by dsimp only [r]; grind)
          h1pNN
        have h2 := Rat.mul_le_mul_of_nonneg_right hcoeff1 hrNN
        have h3 : (1 + (3 / 2) * (p : Rat) * u64) * (2 * eta64 + pow2Z (-527)) ≤ pow2Z (-520) := by
          have ha : 1 + (3 / 2) * (p : Rat) * u64 ≤ 2 := by grind
          have hb : 2 * eta64 ≤ pow2Z (-527) := by
            unfold eta64; have := pow2Z_le_of_le (show (-1075 : Int) ≤ -528 by omega)
            have h527 : 2 * pow2Z (-528) = pow2Z (-527) := by rw [← pow2Z_add_one]; rfl
            grind
          have hc := rat_mul_le_mul_nn h1pNN
            (by have := eta64_pos; have := pow2Z_pos (-527); grind : 0 ≤ 2 * eta64 + pow2Z (-527))
            ha (by grind : 2 * eta64 + pow2Z (-527) ≤ 2 * pow2Z (-527))
          have h525 : 2 * (2 * pow2Z (-527)) = pow2Z (-525) := by
            rw [show (-525 : Int) = -527 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]
          have hlt := pow2Z_le_of_le (show (-525 : Int) ≤ -520 by omega); grind
        dsimp only [V] at h1 ⊢; grind
      grind
    · intro hBig
      have hupBig : pow2Z (-450) ≤ f64ValRat (f64NextUp (f64Sqrt acc)) :=
        Rat.le_trans hBig (Rat.le_of_lt (f64ValRat_lt_nextUp hrFin hupFin))
      have hnoEta := h1054_le_sq _ hupBig
      let V := (1 + (3 / 2) * (p : Rat) * u64) * ((1 + u64) * f64ValRat (f64NextUp (f64Sqrt acc)))
      have hVnn : 0 ≤ V := Rat.mul_nonneg h1pNN
        (Rat.mul_nonneg (by have := u64_pos; grind) hupNN)
      have hvSq : rangeSum g0 g1 (fun j => ratSq (v j)) ≤ ratSq V := by
        have h1 : ratSq (f64ValRat (f64NextUp (f64Sqrt acc))) + pow2Z (-1054) ≤
            ratSq ((1 + u64) * f64ValRat (f64NextUp (f64Sqrt acc))) := by
          have ha : 1 + u64 ≤ ratSq (1 + u64) := by
            have := u64_pos; have := ratSq_nonneg u64; unfold ratSq at this ⊢; grind
          have hm := Rat.mul_le_mul_of_nonneg_right ha
            (ratSq_nonneg (f64ValRat (f64NextUp (f64Sqrt acc))))
          have heq : ratSq (1 + u64) * ratSq (f64ValRat (f64NextUp (f64Sqrt acc))) =
              ratSq ((1 + u64) * f64ValRat (f64NextUp (f64Sqrt acc))) := by unfold ratSq; grind
          grind
        have h2 := Rat.mul_le_mul_of_nonneg_left h1 (ratSq_nonneg (1 + (3 / 2) * (p : Rat) * u64))
        have heq : ratSq (1 + (3 / 2) * (p : Rat) * u64) *
            ratSq ((1 + u64) * f64ValRat (f64NextUp (f64Sqrt acc))) = ratSq V := by
          dsimp only [V]; unfold ratSq; grind
        rw [heq] at h2; exact Rat.le_trans hsumV_le1 h2
      have huSq : rangeSum g0 g1 (fun j => ratSq (u j)) ≤ ratSq (V + sz * e) :=
        rat_minkowski_rangeSum hg01 hg1p hVnn (Rat.mul_nonneg Rat.natCast_nonneg heNN) hvSq hszSqE
          fun j _ _ => by
            have htri := rat_abs_add_le (v j) (-(v j - u j))
            rw [show v j + -(v j - u j) = u j by grind, rat_abs_neg] at htri; exact htri
      have hLle : L ≤ V + sz * e :=
        rat_le_of_sq_le hL
          (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := g1 - g0)) heNN; grind)
          (Rat.le_trans hlSq huSq)
      have hVbd : V ≤ (1 + 6 * (p : Rat) * u64) * r := by
        have h1 := Rat.mul_le_mul_of_nonneg_left hupLe
          (Rat.mul_nonneg h1pNN (by have := u64_pos; grind : 0 ≤ 1 + u64))
        have hprod : (1 + (3 / 2) * (p : Rat) * u64) * (1 + u64) * (1 + 2 * u64) ≤
            1 + (11 / 2) * (p : Rat) * u64 := by
          have ha : (1 + u64) * (1 + 2 * u64) ≤ 1 + 4 * u64 := by
            have := Rat.mul_le_mul_of_nonneg_right u64_le_half_z (Rat.le_of_lt u64_pos); grind
          have hb : 4 * u64 ≤ 2 * (p : Rat) * u64 := by
            have := Rat.mul_le_mul_of_nonneg_right hpGe2 (Rat.le_of_lt u64_pos); grind
          have hc : (3 / 2) * (p : Rat) * u64 * (4 * u64) ≤ (p : Rat) * u64 := by
            have hd : (3 / 2) * (4 * u64) ≤ 1 := by
              unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(3 : Nat) by omega)
              rw [pow2Z_neg_eq 3 (by omega)] at h; grind
            have hm := Rat.mul_le_mul_of_nonneg_right hd
              (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos)); grind
          have hm := Rat.mul_le_mul_of_nonneg_left ha h1pNN
          grind
        have h2e : (1 + (3 / 2) * (p : Rat) * u64) * (1 + u64) * (2 * eta64) ≤
            (1 / 2) * (p : Rat) * u64 * r := by
          have ha : (1 + (3 / 2) * (p : Rat) * u64) * (1 + u64) ≤ 4 := by
            have hle2 : 1 + (3 / 2) * (p : Rat) * u64 ≤ 2 := by grind
            have h1u2 : 1 + u64 ≤ 2 := by have := u64_le_half_z; grind
            have := rat_mul_le_mul_nn h1pNN (by have := u64_pos; grind : 0 ≤ 1 + u64) hle2 h1u2
            grind
          have hb : 4 * (2 * eta64) ≤ pow2Z (-503) := by
            unfold eta64; have := pow2Z_le_of_le (show (-1075 : Int) ≤ -506 by omega)
            have h503 : 8 * pow2Z (-506) = pow2Z (-503) := by
              rw [show (-503 : Int) = -506 + 1 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one,
                pow2Z_add_one]; grind
            grind
          have hc : pow2Z (-503) ≤ u64 * r := by
            have h1' : pow2Z (-450) * u64 = pow2Z (-503) := by unfold u64; rw [← pow2Z_add]; rfl
            have h2' := Rat.mul_le_mul_of_nonneg_right hBig (Rat.le_of_lt u64_pos); grind
          have hd := Rat.mul_le_mul_of_nonneg_right (show (1 : Rat) ≤ (1 / 2) * (p : Rat) by grind)
            (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hrNN)
          have he := Rat.mul_le_mul_of_nonneg_right ha (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
          grind
        have hmain := Rat.mul_le_mul_of_nonneg_right hprod hrNN
        dsimp only [V, r] at h1 hmain h2e ⊢; grind
      grind

/-- Midpoint rounding bound for `tm = 0.5 * (lo + hi)` when `0 ≤ lo ≤ hi ≤ pow2Z 480`. -/
public theorem sgl_midpoint_err {lo hi : BitVec 64}
    (hloF : f64IsFinite lo = true) (hhiF : f64IsFinite hi = true)
    (hloNN : 0 ≤ f64ValRat lo) (hle : f64ValRat lo ≤ f64ValRat hi)
    (hhiBd : f64ValRat hi ≤ pow2Z 480) :
    let sum := f64Add lo hi
    let tm := f64Mul 0x3FE0000000000000#64 sum
    (UnpackedFloat.add .binary64 (unpackFloat .d lo) (unpackFloat .d hi)).isNaN = false ∧
    f64IsFinite sum = true ∧
    (UnpackedFloat.mul .binary64 (unpackFloat .d 0x3FE0000000000000#64)
      (unpackFloat .d sum)).isNaN = false ∧
    f64IsFinite tm = true ∧ 0 ≤ f64ValRat tm ∧
    (f64ValRat tm - (f64ValRat lo + f64ValRat hi) / 2).abs ≤
      (2 + u64) * u64 * f64ValRat hi + eta64 ∧
    (pow2Z (-398) ≤ f64ValRat hi → pow2Z (-400) ≤ f64ValRat tm) := by
  intro sum tm
  have hsumNN : 0 ≤ f64ValRat lo + f64ValRat hi := by grind
  have ⟨hsumNNan, hsumNO⟩ := fadd_nearestOrOverflow hloF hhiF
  have hsumF : f64IsFinite sum = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hsumNO ?_
    rw [rat_abs_of_nn hsumNN]
    exact pow2Z_le_lt_maxFinP_z
      (Rat.le_trans (by grind : f64ValRat lo + f64ValRat hi ≤ 2 * f64ValRat hi)
        (pow2Z_two_mul_le_z hhiBd (c := 481) (by omega))) (by omega)
  have hsumRel := fadd_exact_subnormal_relErr hloF hhiF hsumF
  rw [rat_abs_of_nn hsumNN, rat_abs_le_iff] at hsumRel
  have hsumValNN : 0 ≤ f64ValRat sum := by
    have := Rat.mul_nonneg (by have := u64_le_half_z; grind : 0 ≤ 1 - u64) hsumNN; grind
  have hsumLe482 : f64ValRat sum ≤ pow2Z 482 := by
    have h1 : (1 + u64) * (f64ValRat lo + f64ValRat hi) ≤ 2 * (2 * pow2Z 480) := by
      have := rat_mul_le_mul_nn (by have := u64_pos; grind : 0 ≤ 1 + u64) hsumNN
        (by have := u64_le_half_z; grind : 1 + u64 ≤ 2)
        (by grind : f64ValRat lo + f64ValRat hi ≤ 2 * pow2Z 480)
      grind
    have h482 : 2 * (2 * pow2Z 480) = pow2Z 482 := by
      rw [show (482 : Int) = 480 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]
    grind
  have ⟨htmNNan, htmNO⟩ := fmul_nearestOrOverflow f64IsFinite_half hsumF
  have htmF : f64IsFinite tm = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt htmNO ?_
    rw [f64ValRat_half, rat_abs_of_nn (by grind : 0 ≤ (1 / 2) * f64ValRat sum)]
    exact pow2Z_le_lt_maxFinP_z (by grind : (1 / 2) * f64ValRat sum ≤ pow2Z 482) (by omega)
  have htmMix := fmul_mixedRnErr f64IsFinite_half hsumF htmF
  unfold MixedRnErr at htmMix
  rw [f64ValRat_half, rat_abs_of_nn (by grind : 0 ≤ (1 / 2) * f64ValRat sum),
    rat_abs_le_iff] at htmMix
  have htmNN : 0 ≤ f64ValRat tm := by
    have hnear := fmul_isNearestF64 f64IsFinite_half hsumF htmF
    have h0le := hnear.2 0#64 f64IsFinite_zero
    rw [f64ValRat_zero, f64ValRat_half] at h0le
    rw [rat_abs_eq (0 - _), rat_abs_eq (f64ValRat tm - _)] at h0le
    split at h0le <;> split at h0le <;> grind
  have herr : (f64ValRat tm - (f64ValRat lo + f64ValRat hi) / 2).abs ≤
      (2 + u64) * u64 * f64ValRat hi + eta64 := by
    have h1 : (1 / 2) * f64ValRat sum ≤ (1 + u64) * f64ValRat hi := by
      have hm := Rat.mul_le_mul_of_nonneg_left
        (show f64ValRat lo + f64ValRat hi ≤ 2 * f64ValRat hi by grind)
        (by have := u64_pos; grind : 0 ≤ 1 + u64); grind
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt u64_pos)
    have h3 : u64 * ((f64ValRat lo + f64ValRat hi) / 2) ≤ u64 * f64ValRat hi := by
      have := Rat.mul_le_mul_of_nonneg_left
        (show (f64ValRat lo + f64ValRat hi) / 2 ≤ f64ValRat hi by grind)
        (Rat.le_of_lt u64_pos); grind
    rw [rat_abs_le_iff]; grind
  refine ⟨hsumNNan, hsumF, htmNNan, htmF, htmNN, herr, fun hge => ?_⟩
  have hmidGe : pow2Z (-399) ≤ (f64ValRat lo + f64ValRat hi) / 2 := by
    have h398 : pow2Z (-398) = 2 * pow2Z (-399) := by rw [← pow2Z_add_one]; rfl
    grind
  have h399 : pow2Z (-399) = 2 * pow2Z (-400) := by rw [← pow2Z_add_one]; rfl
  have h2u : (2 + u64) * u64 ≤ 1 / 8 := by
    unfold u64; have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -(5 : Nat) by omega)
    rw [pow2Z_neg_eq 5 (by omega)] at h1
    have := Rat.mul_le_mul_of_nonneg_right (by grind : 2 + pow2Z (-53) ≤ 3)
      (Rat.le_of_lt (pow2Z_pos (-53))); grind
  have heta : eta64 ≤ (1 / 4) * pow2Z (-400) := by
    unfold eta64; have h1 := pow2Z_le_of_le (show (-1075 : Int) ≤ -402 by omega)
    have h400 : pow2Z (-400) = 4 * pow2Z (-402) := by
      rw [show (-400 : Int) = -402 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
    grind
  have hsub := Rat.mul_le_mul_of_nonneg_right h2u (by grind : 0 ≤ f64ValRat hi)
  rw [rat_abs_le_iff] at herr; grind

/-! ## 2. Soft-Threshold Bound, `T0_sgl` Envelope, & Opaque Rational Bisection Witnesses -/

public theorem ratSoftAsym_abs_le {lp ln c : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    (ratSoftAsym lp ln c).abs ≤ c.abs := by
  unfold ratSoftAsym
  by_cases h1 : lp < c
  · simp only [h1, ↓reduceIte]
    rw [rat_abs_of_nn (by grind : 0 ≤ c - lp), rat_abs_of_nn (by grind : 0 ≤ c)]; grind
  · by_cases h2 : c < -ln
    · simp only [h1, h2, ↓reduceIte]
      rw [rat_abs_eq (c + ln), rat_abs_eq c]
      simp only [show ¬(0 ≤ c + ln) by grind, show ¬(0 ≤ c) by grind, ↓reduceIte]; grind
    · simp only [h1, h2, ↓reduceIte, show (0 : Rat).abs = 0 by decide]; exact rat_abs_nonneg c

public theorem sgl_ε_elit_le_blk {P : UnifiedProb} (R : Tier2BlockRegime P) :
    R.ε_elit ≤ R.ε_blk := by
  unfold Tier2BlockRegime.ε_blk Tier2BlockRegime.ε_sgl
  have h1a : 0 ≤ (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
      (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) (Rat.le_of_lt u64_pos))
      (Rat.le_of_lt R.T0_sgl_pos)
    have := eta64_pos
    have := rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)
    have htw : 0 ≤ R.T0_sgl + R.M_w / R.ρMin := by
      have := R.T0_sgl_pos; have := rat_div_nonneg R.hMw R.hρMinPos; grind
    have := Rat.mul_nonneg htw R.γ_sgl_rel_nonneg; grind
  have h1 := Rat.mul_nonneg (rat_div_nonneg R.M_z_nonneg R.hwMinPos) h1a
  have h2 := Rat.mul_nonneg (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
  have h3 := rat_div_nonneg
    (by have := R.δ_z_nonneg; have := R.M_z_nonneg
        have h16 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16)
          (Rat.le_of_lt u64_pos)) (by grind : 0 ≤ R.M_z + R.δ_z)
        grind : 0 ≤ R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) R.hρMinPos
  have := pow2Z_pos (-330); grind

/-- Exact `sglProxNormSq g Lg β R.T0_sgl ≤ ratSq R.T0_sgl` for any `0 ≤ Lg ≤ R.L_max` and
box-feasible `β` with `∀ c, |β c| ≤ R.M_β`. -/
public theorem sgl_T0_top_ok {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    {Lg : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β) :
    (∀ j : Fin P.p, (Lg * β j + P.corr β j).abs ≤ R.M_z) ∧
    (∀ j : Fin P.p, (P.sglProxInfCoord Lg β j).abs ≤ R.M_z / R.ρMin + R.M_β) ∧
    P.sglProxNormSq gF Lg β R.T0_sgl ≤ ratSq R.T0_sgl := by
  have hzBd : ∀ j : Fin P.p, (Lg * β j + P.corr β j).abs ≤ R.M_z := fun j => by
    have htri := rat_abs_add_le (Lg * β j) (P.corr β j)
    rw [rat_abs_mul, rat_abs_of_nn hLgNN] at htri
    have h1 := rat_mul_le_mul_nn hLgNN (rat_abs_nonneg _) hLgLe (hβBd j)
    have h2 := P.corr_abs_le_of_bounds R.hMX R.hMy R.hMβ R.hX R.hy hβBd j
    unfold Tier2BlockRegime.M_z Tier2BlockRegime.M_r; grind
  have hinfBd : ∀ j : Fin P.p,
      (P.sglProxInfCoord Lg β j).abs ≤ R.M_z / R.ρMin + R.M_β := fun j => by
    unfold UnifiedProb.sglProxInfCoord
    let s := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
    have hcl := optClamp_abs_le_add_feas (u := s / (Lg + P.rho j)) (P.hbox j) (hBox j)
    have hA : R.ρMin ≤ Lg + P.rho j := by have := R.hrhoLo j; grind
    have hApos : 0 < Lg + P.rho j := by have := R.hρMinPos; grind
    have hAne : Lg + P.rho j ≠ 0 := by grind
    have hdivAbs : (s / (Lg + P.rho j)).abs = s.abs / (Lg + P.rho j) := by
      have hm := rat_abs_mul (s / (Lg + P.rho j)) (Lg + P.rho j)
      have hmul : s / (Lg + P.rho j) * (Lg + P.rho j) = s := by grind
      rw [rat_abs_of_nn (Rat.le_of_lt hApos), hmul] at hm; grind
    have hsLe : s.abs ≤ R.M_z :=
      Rat.le_trans (ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j)) (hzBd j)
    have hinv := rat_one_div_le_one_div R.hρMinPos hA
    have hqLe : s.abs / (Lg + P.rho j) ≤ R.M_z / R.ρMin := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right hsLe
        (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hApos)
      have hm2 := Rat.mul_le_mul_of_nonneg_left hinv R.M_z_nonneg
      have he1 : s.abs * (1 / (Lg + P.rho j)) = s.abs / (Lg + P.rho j) := by grind
      have he2 : R.M_z * (1 / R.ρMin) = R.M_z / R.ρMin := by grind
      have he3 : R.M_z * (1 / (Lg + P.rho j)) = R.M_z / (Lg + P.rho j) := by grind
      grind
    have := hβBd j; dsimp only [s] at hcl hdivAbs hqLe; grind
  refine ⟨hzBd, hinfBd, ?_⟩
  have hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j := fun j => by
    have := R.hrhoLo j; have := R.hρMinPos; grind
  have hsumLe : P.sglProxNormSq gF Lg β R.T0_sgl ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq (R.M_z / R.ρMin + R.M_β) := by
    unfold UnifiedProb.sglProxNormSq
    rw [← P.rangeSum_const_eq_size gF]
    refine rangeSum_le fun j _ _ => rat_sq_le_sq_of_abs_le ?_
    have hnn : 0 ≤ R.M_z / R.ρMin + R.M_β := by
      have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind
    rw [rat_abs_of_nn hnn]
    exact Rat.le_trans (P.sglProxCoord_abs_le_inf gF hApos R.T0_sgl_pos β j) (hinfBd j)
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)
  have hpGe1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hszP2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ ratSq (P.p : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hpGe1 (Rat.natCast_nonneg (a := P.p))
    unfold ratSq; grind
  have hle1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq (R.M_z / R.ρMin + R.M_β) ≤
      ratSq ((P.p : Rat) * (R.M_z / R.ρMin + R.M_β)) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hszP2 (ratSq_nonneg (R.M_z / R.ρMin + R.M_β))
    have heq : ratSq (P.p : Rat) * ratSq (R.M_z / R.ρMin + R.M_β) =
        ratSq ((P.p : Rat) * (R.M_z / R.ρMin + R.M_β)) := by unfold ratSq; grind
    grind
  have hle2 : ratSq ((P.p : Rat) * (R.M_z / R.ρMin + R.M_β)) ≤ ratSq R.T0_sgl := by
    refine rat_sq_le_sq_of_abs_le ?_
    have hnn : 0 ≤ (P.p : Rat) * (R.M_z / R.ρMin + R.M_β) :=
      Rat.mul_nonneg Rat.natCast_nonneg
        (by have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind)
    rw [rat_abs_of_nn hnn, rat_abs_of_nn (Rat.le_of_lt R.T0_sgl_pos)]
    unfold Tier2BlockRegime.T0_sgl; grind
  exact Rat.le_trans hsumLe (Rat.le_trans hle1 hle2)

/-- Opaque existential wrapper for `P.sglRatBisect` at depth `k`, preventing `whnf` blowup
on concrete depths like `k = 100`! -/
public theorem sgl_ratBisect_exists (P : UnifiedProb) (gF : Fin P.effNg) {Lg T0 : Rat}
    (β : RVec P.p) (hT0 : 0 < T0) (hTop : P.sglProxNormSq gF Lg β T0 ≤ ratSq T0) (k : Nat) :
    ∃ a b : Rat, 0 ≤ a ∧ a < b ∧ b ≤ T0 ∧ b - a = T0 / pow2Nat k ∧
      P.sglProxNormSq gF Lg β b ≤ ratSq b ∧
      (0 < a → ratSq a < P.sglProxNormSq gF Lg β a) := by
  have h := P.sglRatBisect_inv gF β hT0 hTop k
  generalize P.sglRatBisect gF Lg β T0 k = ab at h
  exact ⟨ab.1, ab.2, h⟩

/-- Opaque existential wrapper for `UnifiedProb.ratSqrtBracket` at depth `k` (`k = 1600` safe!). -/
public theorem sgl_ratSqrtBracket_exists {a T0 : Rat} (ha : 0 ≤ a) (hT0 : 0 ≤ T0)
    (hTop : a ≤ ratSq T0) (k : Nat) :
    ∃ lo hi : Rat, 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ T0 ∧ hi - lo = T0 / pow2Nat k ∧
      ratSq lo ≤ a ∧ a ≤ ratSq hi := by
  have h := UnifiedProb.ratSqrtBracket_inv ha hT0 hTop k
  generalize UnifiedProb.ratSqrtBracket a T0 k = lh at h
  exact ⟨lh.1, lh.2, h⟩

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
