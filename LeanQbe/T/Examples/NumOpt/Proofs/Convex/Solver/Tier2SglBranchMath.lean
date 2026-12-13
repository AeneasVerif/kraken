/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglBisectMath
import LeanQbe.T.FlatLemmas
import Init.Grind

/-!
# `NumOpt.Proofs.Solver.Tier2SglBranchMath`: Bisection Invariants & All-Branch Loop-2 Accuracy

Pure zero-FrameCalc math lemmas (`<= std3`) completing the SGL accuracy chain:
1. `SglBisectInv`, `SglBisectRes`, `sgl_bisect_init_pure`, `sgl_bisect_step_pure`, and
   `sgl_bisect_exit_pure` (52-step / early-break bisection invariant & exit accuracy).
2. `sgl_unb_coord_err_pure`: closed-form `uniform_unb` accuracy (`≤ R.ε_sgl`).
3. `sgl_zeroBox_coord_err_pure`: `zero_in_box ∧ s_norm ≤ gw` accuracy (`≤ R.ε_sgl`).
4. `sgl_tStar_coord_err_pure`: general `t_star > 0` / `t_star = 0` accuracy (`≤ R.ε_sgl`),
   covering normal mode, tiny-radius mode (finite or `+∞` `gw / t_star`), and `1 ≤ R.γ_sgl_rel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBranchMath

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBisectMath
open Float.Model

/-! ## 1. Deterministic Word Evaluators & Bisection Loop Invariant (`SglBisectInv`) -/

private theorem pow2Z_neg_eq'' (k : Nat) (hk : 0 < k) :
    pow2Z (-(k : Int)) = 1 / ((2 ^ k : Nat) : Rat) :=
  pow2Z_neg_nat_eq k hk

private theorem ratSq_div (a b : Rat) (hb : b ≠ 0) : ratSq a / ratSq b = ratSq (a / b) := by
  unfold ratSq; grind

private theorem pow2Z_div_pow2Nat_le (a : Int) (k : Nat) (b : Int) (h : a - (k : Int) ≤ b) :
    pow2Z a / pow2Nat k ≤ pow2Z b := by
  rw [← pow2Z_ofNat k, rat_div_le_iff (pow2Z_pos (k : Int)), ← pow2Z_add]
  exact pow2Z_le_of_le (by omega)

@[expose] public def sglZjWord (LgW : BitVec 64) (betaWs gradWs : List (BitVec 64)) (j : Nat) :
    BitVec 64 :=
  f64Add (f64Mul LgW (betaWs.getD j 0#64)) (gradWs.getD j 0#64)

@[expose] public def sglXInfWord (pb : ProbBufs) (LgW : BitVec 64)
    (betaWs gradWs : List (BitVec 64)) (j : Nat) : BitVec 64 :=
  vsolvScalarProxStep (sglZjWord LgW betaWs gradWs j)
    (f64Add LgW (pb.rhoWs.getD j 0#64))
    (pb.lpWs.getD j 0#64) (pb.lnWs.getD j 0#64) (pb.loWs.getD j 0#64) (pb.hiWs.getD j 0#64)

@[expose] public def sglXFlWord (pb : ProbBufs) (LgW gwW tmW : BitVec 64)
    (betaWs gradWs : List (BitVec 64)) (j : Nat) : BitVec 64 :=
  vsolvScalarProxStep (sglZjWord LgW betaWs gradWs j)
    (f64Add (f64Add LgW (pb.rhoWs.getD j 0#64)) (f64Div gwW tmW))
    (pb.lpWs.getD j 0#64) (pb.lnWs.getD j 0#64) (pb.loWs.getD j 0#64) (pb.hiWs.getD j 0#64)

/-- Tiny-radius certificate when `hi_t` drops below `pow2Z (-398)` (either initially via `t_hi`,
or at a verified evaluation `tmHit ∈ [pow2Z (-400), pow2Z (-398))`). -/
@[expose] public def SglTinyWitness {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (pb : ProbBufs) (LgW gwW tHi : BitVec 64) (betaWs gradWs : List (BitVec 64))
    (aEx hiVal : Rat) : Prop :=
  hiVal < pow2Z (-398) ∧
  ((f64ValRat tHi < pow2Z (-398) ∧ hiVal ≤ f64ValRat tHi) ∨
   ∃ tmHit : BitVec 64,
     f64IsFinite tmHit = true ∧
     pow2Z (-400) ≤ f64ValRat tmHit ∧ f64ValRat tmHit < pow2Z (-398) ∧
     hiVal ≤ f64ValRat tmHit ∧
     (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
       (f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val)).abs ≤ pow2Z (-397)) ∧
     (R.γ_sgl_rel < 1 →
       aEx ≤ f64ValRat tmHit + (f64ValRat tmHit + P.gWeight gF / R.ρMin) * (R.γ_sgl_rel / 2)))

/-- Outer 52-step loop invariant for `bwen_vsolv_sgl_bisect_t`. -/
@[expose] public def SglBisectInv {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (pb : ProbBufs) (LgW gwW tHi : BitVec 64) (betaWs gradWs : List (BitVec 64))
    (aEx bEx : Rat) (loT hiT : BitVec 64) (bi : Nat) : Prop :=
  let δm := (2 + u64) * u64 * f64ValRat tHi + eta64
  f64IsFinite loT = true ∧ f64IsFinite hiT = true ∧
  0 ≤ f64ValRat loT ∧ f64ValRat loT ≤ f64ValRat hiT ∧ f64ValRat hiT ≤ f64ValRat tHi ∧
  ((pow2Z (-398) ≤ f64ValRat hiT ∧
    f64ValRat hiT - f64ValRat loT ≤ f64ValRat tHi / pow2Nat bi + 2 * δm ∧
    (R.γ_sgl_rel < 1 →
      f64ValRat loT ≤ bEx + (R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel ∧
      aEx ≤ f64ValRat hiT + ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel)) ∨
   SglTinyWitness R gF pb LgW gwW tHi betaWs gradWs aEx (f64ValRat hiT))

/-- Exit guarantee of `bwen_vsolv_sgl_bisect_t` for `tStar = 0.5 * (loT + hiT)`. -/
@[expose] public def SglBisectRes {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (pb : ProbBufs) (LgW gwW tHi : BitVec 64) (betaWs gradWs : List (BitVec 64))
    (aEx bEx : Rat) (tStar : BitVec 64) : Prop :=
  f64IsFinite tStar = true ∧ 0 ≤ f64ValRat tStar ∧ f64ValRat tStar ≤ pow2Z 481 ∧
  (1 ≤ R.γ_sgl_rel ∨
   (pow2Z (-400) ≤ f64ValRat tStar ∧ f64ValRat tStar ≤ pow2Z 480 ∧
    (f64ValRat tStar - bEx).abs ≤
      (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
      (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) ∨
   (∃ hiVal : Rat, f64ValRat tStar ≤ (1 + 4 * u64) * hiVal + eta64 ∧
     SglTinyWitness R gF pb LgW gwW tHi betaWs gradWs aEx hiVal))

public theorem sgl_bisect_init_pure {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (pb : ProbBufs) {LgW gwW tHi : BitVec 64} {betaWs gradWs : List (BitVec 64)}
    {aEx bEx : Rat} (hbPos : 0 < bEx)
    (htHiF : f64IsFinite tHi = true) (htHiNN : 0 ≤ f64ValRat tHi)
    (htHiA : R.γ_sgl_rel < 1 →
      aEx ≤ f64ValRat tHi + ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel) :
    SglBisectInv R gF pb LgW gwW tHi betaWs gradWs aEx bEx 0#64 tHi 0 := by
  refine ⟨f64IsFinite_zero, htHiF, by rw [f64ValRat_zero]; decide,
    by rw [f64ValRat_zero]; exact htHiNN, Rat.le_refl, ?_⟩
  by_cases hge : pow2Z (-398) ≤ f64ValRat tHi
  · left
    have hδnn : 0 ≤ (2 + u64) * u64 * f64ValRat tHi + eta64 := by
      have := Rat.mul_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 + u64)
        (Rat.le_of_lt u64_pos)) htHiNN
      have := eta64_pos; grind
    refine ⟨hge, ?_, fun hγ => ⟨?_, htHiA hγ⟩⟩
    · rw [f64ValRat_zero, show pow2Nat 0 = 1 from rfl]; grind
    · rw [f64ValRat_zero]
      have := Rat.mul_nonneg (show 0 ≤ R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin) by
        have := R.T0_sgl_pos; have := rat_div_nonneg R.hMw R.hρMinPos; grind) R.γ_sgl_rel_nonneg
      grind
  · right; exact ⟨by grind, Or.inl ⟨by grind, Rat.le_refl⟩⟩

public theorem sgl_bisect_step_pure {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (hkind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    (pb : ProbBufs) {LgW gwW tHi loT hiT tmW x2 : BitVec 64}
    {betaWs gradWs : List (BitVec 64)} {Lg aEx bEx : Rat} {bi : Nat}
    (_hLgV : f64ValRat LgW = Lg) (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hbT0 : bEx ≤ R.T0_sgl)
    (hbOk : P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    (htHiBd : f64ValRat tHi ≤ pow2Z 480)
    (hInv : SglBisectInv R gF pb LgW gwW tHi betaWs gradWs aEx bEx loT hiT bi)
    (htmEq : tmW = f64Mul 0x3FE0000000000000#64 (f64Add loT hiT))
    (hloLt : f64ValRat loT < f64ValRat tmW) (htmLt : f64ValRat tmW < f64ValRat hiT)
    (hEval : pow2Z (-398) ≤ f64ValRat hiT →
      f64IsFinite x2 = true ∧ 0 ≤ f64ValRat x2 ∧ f64ValRat x2 ≤ pow2Z 1020 ∧
      (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
        (f64ValRat (sglXFlWord pb LgW gwW tmW betaWs gradWs j.val) -
          P.sglProxCoord gF Lg β j (f64ValRat tmW)).abs ≤
          f64ValRat tmW * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64) ∧
      ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF)
          (fun j : Fin P.p => ratSq (f64ValRat (sglXFlWord pb LgW gwW tmW betaWs gradWs j.val))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat x2 ∧
      f64ValRat x2 ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF)
          (fun j : Fin P.p => ratSq (f64ValRat (sglXFlWord pb LgW gwW tmW betaWs gradWs j.val))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64)) :
    let rt := f64Sqrt x2
    let loT' := if fcmpLeaf .gt .d rt tmW then tmW else loT
    let hiT' := if fcmpLeaf .gt .d rt tmW then hiT else tmW
    SglBisectInv R gF pb LgW gwW tHi betaWs gradWs aEx bEx loT' hiT' (bi + 1) := by
  intro rt loT' hiT'
  rcases hInv with ⟨hloF, hhiF, hloNN, hlohi, hhiThi, hMode⟩
  have hmid := sgl_midpoint_err hloF hhiF hloNN hlohi (Rat.le_trans hhiThi htHiBd)
  rcases hmid with ⟨_, _, _, htmF, htmNN, htmErr, htm400⟩
  rw [← htmEq] at htmF htmNN htmErr htm400
  have hδm : (f64ValRat tmW - (f64ValRat loT + f64ValRat hiT) / 2).abs ≤
      (2 + u64) * u64 * f64ValRat tHi + eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hhiThi
      (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 + u64) (Rat.le_of_lt u64_pos))
    grind
  have hBasic : f64IsFinite loT' = true ∧ f64IsFinite hiT' = true ∧
      0 ≤ f64ValRat loT' ∧ f64ValRat loT' ≤ f64ValRat hiT' ∧ f64ValRat hiT' ≤ f64ValRat tHi := by
    dsimp only [loT', hiT']; by_cases hgt : fcmpLeaf .gt .d rt tmW = true
    · simp only [hgt, ↓reduceIte]; exact ⟨htmF, hhiF, htmNN, Rat.le_of_lt htmLt, hhiThi⟩
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hloF, htmF, hloNN, Rat.le_of_lt hloLt, Rat.le_trans (Rat.le_of_lt htmLt) hhiThi⟩
  refine ⟨hBasic.1, hBasic.2.1, hBasic.2.2.1, hBasic.2.2.2.1, hBasic.2.2.2.2, ?_⟩
  rcases hMode with ⟨hhiGe, hwidth, hγBds⟩ | ⟨hhiSmall, hTiny⟩
  · -- Was in normal mode (`pow2Z (-398) ≤ hiT`) -> `tmW ≥ pow2Z (-400)`!
    have htmLo : pow2Z (-400) ≤ f64ValRat tmW := htm400 hhiGe
    obtain ⟨hx2F, hx2NN, hx2Le, hxErr, hxLo, hxHi⟩ := hEval hhiGe
    have hsub := sgl_bisect_sublinear_invert R gF hkind hgwPos hsz2 hLgNN hLgLe hBox hβBd
      ha0 hab hbT0 hbOk haOk htmLo hx2F hx2NN hx2Le hxErr hxLo hxHi
    rcases hsub with ⟨hrtF, hrtNN, hxCoord, hSubγ⟩
    have hwidthNext : ∀ (l' h' : BitVec 64),
        (l' = tmW ∧ h' = hiT ∨ l' = loT ∧ h' = tmW) →
        f64ValRat h' - f64ValRat l' ≤
          f64ValRat tHi / pow2Nat (bi + 1) + 2 * ((2 + u64) * u64 * f64ValRat tHi + eta64) := by
      intro l' h' hcases
      have hpowS : pow2Nat (bi + 1) = 2 * pow2Nat bi := rfl
      have hhalf : (f64ValRat tHi / pow2Nat bi) / 2 = f64ValRat tHi / pow2Nat (bi + 1) := by
        rw [hpowS]; have : pow2Nat bi ≠ 0 := by have := pow2Nat_pos bi; grind
        grind
      rw [rat_abs_le_iff] at hδm
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
    by_cases hgt : fcmpLeaf .gt .d rt tmW = true
    · -- `rt > tmW` -> `loT' = tmW`, `hiT' = hiT` (stays in normal mode!)
      have hgtR : f64ValRat tmW < f64ValRat rt := (fcmpLeaf_eq_rat_gt hrtF htmF).mp hgt
      dsimp only [loT', hiT']; simp only [hgt, ↓reduceIte]
      left
      refine ⟨hhiGe, hwidthNext tmW hiT (Or.inl ⟨rfl, rfl⟩), fun hγ =>
        ⟨(hSubγ hγ).1 hgtR, (hγBds hγ).2⟩⟩
    · -- `rt ≤ tmW` -> `loT' = loT`, `hiT' = tmW`
      have hleR : f64ValRat rt ≤ f64ValRat tmW := by
        by_cases hlt : f64ValRat tmW < f64ValRat rt
        · exact absurd ((fcmpLeaf_eq_rat_gt hrtF htmF).mpr hlt) hgt
        · grind
      dsimp only [loT', hiT']; simp only [hgt, Bool.false_eq_true, ↓reduceIte]
      by_cases htmGe : pow2Z (-398) ≤ f64ValRat tmW
      · left
        refine ⟨htmGe, hwidthNext loT tmW (Or.inr ⟨rfl, rfl⟩), fun hγ =>
          ⟨(hγBds hγ).1, ((hSubγ hγ).2 hleR).1⟩⟩
      · -- Drops into tiny-radius mode at `tmHit := tmW ∈ [pow2Z (-400), pow2Z (-398))`!
        right
        refine ⟨by grind, Or.inr ⟨tmW, htmF, htmLo, by grind, Rat.le_refl, ?_, fun hγ =>
          ((hSubγ hγ).2 hleR).2 (by grind)⟩⟩
        intro j h0 h1
        have hc := hxCoord j h0 h1
        have hpu4 : 4 * (P.p : Rat) * u64 ≤ 1 / 2 := by
          have hp20 := dim_le_pow2Z20_z P.hp.2
          have h1' := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos) hp20
            u64_le_pow2Z_z (c := -33) (by omega)
          have h2' := pow2Z_le_of_le (show (-33 : Int) ≤ -(4 : Nat) by omega)
          rw [pow2Z_neg_eq'' 4 (by omega)] at h2'; grind
        have h1p : (1 + 4 * (P.p : Rat) * u64) * f64ValRat rt ≤ (3 / 2) * pow2Z (-398) :=
          rat_mul_le_mul_nn
            (show 0 ≤ 1 + 4 * (P.p : Rat) * u64 by
              have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos); grind)
            hrtNN (by grind) (by grind)
        have h520 : pow2Z (-520) ≤ (1 / 2) * pow2Z (-398) := by
          have h399 : (1 / 2 : Rat) * pow2Z (-398) = pow2Z (-399) := by
            rw [show (-398 : Int) = -399 + 1 by omega, pow2Z_add_one]; grind
          rw [h399]; exact pow2Z_le_of_le (by omega)
        have h397 : 2 * pow2Z (-398) = pow2Z (-397) := by rw [← pow2Z_add_one]; rfl
        grind
  · -- Already in tiny-radius mode (`hiT < pow2Z (-398)`): `hiT' ≤ hiT`, preserve witness!
    right
    have hhi'Le : f64ValRat hiT' ≤ f64ValRat hiT := by
      dsimp only [hiT']; by_cases hgt : fcmpLeaf .gt .d rt tmW = true
      · simp only [hgt, ↓reduceIte]; exact Rat.le_refl
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte]; exact Rat.le_of_lt htmLt
    refine ⟨by grind, ?_⟩
    rcases hTiny with ⟨h1, h2⟩ | ⟨tmHit, h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl ⟨h1, Rat.le_trans hhi'Le h2⟩
    · exact Or.inr ⟨tmHit, h1, h2, h3, Rat.le_trans hhi'Le h4, h5, h6⟩

/-- Discharges `SglBisectRes` at exit of `bwen_vsolv_sgl_bisect_t` (either `bi = 52` OR early break
`tm ≤ loT ∨ tm ≥ hiT ∨ !(tm > 0)`). -/
public theorem sgl_bisect_exit_pure {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (pb : ProbBufs) {LgW gwW tHi loT hiT : BitVec 64} {betaWs gradWs : List (BitVec 64)}
    {aEx bEx : Rat} {bi : Nat}
    (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (htHiBd : f64ValRat tHi ≤ pow2Z 480)
    (htHiγ : R.γ_sgl_rel < 1 →
      f64ValRat tHi ≤ (101 / 100) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel)
    (hInv : SglBisectInv R gF pb LgW gwW tHi betaWs gradWs aEx bEx loT hiT bi)
    (hExit : bi = 52 ∨
      let tm := f64Mul 0x3FE0000000000000#64 (f64Add loT hiT)
      f64ValRat tm ≤ f64ValRat loT ∨ f64ValRat hiT ≤ f64ValRat tm ∨ f64ValRat tm ≤ 0) :
    let tStar := f64Mul 0x3FE0000000000000#64 (f64Add loT hiT)
    (UnpackedFloat.add .binary64 (unpackFloat .d loT) (unpackFloat .d hiT)).isNaN = false ∧
    (UnpackedFloat.mul .binary64 (unpackFloat .d 0x3FE0000000000000#64)
      (unpackFloat .d (f64Add loT hiT))).isNaN = false ∧
    SglBisectRes R gF pb LgW gwW tHi betaWs gradWs aEx bEx tStar := by
  intro tStar
  rcases hInv with ⟨hloF, hhiF, hloNN, hlohi, hhiThi, hMode⟩
  have hmid := sgl_midpoint_err hloF hhiF hloNN hlohi (Rat.le_trans hhiThi htHiBd)
  rcases hmid with ⟨hsumNN, _, hmulNN, htsF, htsNN, htsErr, hts400⟩
  have htsLeHi : f64ValRat tStar ≤ (1 + 4 * u64) * f64ValRat hiT + eta64 := by
    rw [rat_abs_le_iff] at htsErr
    have h2u : (2 + u64) * u64 ≤ 4 * u64 :=
      Rat.mul_le_mul_of_nonneg_right (by have := u64_le_half_z; grind : 2 + u64 ≤ 4)
        (Rat.le_of_lt u64_pos)
    have hm := Rat.mul_le_mul_of_nonneg_right h2u (by grind : 0 ≤ f64ValRat hiT)
    dsimp only [tStar]; grind
  have hts481 : f64ValRat tStar ≤ pow2Z 481 := by
    have h4u : 4 * u64 ≤ 1 / 2 := by
      unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(3 : Nat) by omega)
      rw [pow2Z_neg_eq'' 3 (by omega)] at h; grind
    have h1 : (1 + 4 * u64) * f64ValRat hiT ≤ (3 / 2) * pow2Z 480 :=
      rat_mul_le_mul_nn (by have := u64_pos; grind) (by grind) (by grind)
        (Rat.le_trans hhiThi htHiBd)
    have h2 : eta64 ≤ (1 / 2) * pow2Z 480 := by
      have h479 : (1 / 2 : Rat) * pow2Z 480 = pow2Z 479 := by
        rw [show (480 : Int) = 479 + 1 by omega, pow2Z_add_one]; grind
      rw [h479]; exact Rat.le_trans eta64_le_pow2Z_z (pow2Z_le_of_le (by omega))
    have h481 : 2 * pow2Z 480 = pow2Z 481 := by rw [← pow2Z_add_one]; rfl
    grind
  refine ⟨hsumNN, hmulNN, htsF, htsNN, hts481, ?_⟩
  by_cases hγBig : 1 ≤ R.γ_sgl_rel
  · exact Or.inl hγBig
  · right
    have hγLt1 : R.γ_sgl_rel < 1 := by grind
    rcases hMode with ⟨hhiGe, hwidth, hγBds⟩ | hTiny
    · left
      have htsLo : pow2Z (-400) ≤ f64ValRat tStar := hts400 hhiGe
      have ⟨hloBd, hhiBd⟩ := hγBds hγLt1
      have htHiSmall := htHiγ hγLt1
      let δm := (2 + u64) * u64 * f64ValRat tHi + eta64
      have hδmHi : (f64ValRat tStar - (f64ValRat loT + f64ValRat hiT) / 2).abs ≤ δm := by
        have hm := Rat.mul_le_mul_of_nonneg_left hhiThi
          (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 + u64) (Rat.le_of_lt u64_pos))
        dsimp only [tStar, δm]; grind
      have hts480 : f64ValRat tStar ≤ pow2Z 480 := by
        -- Since `γ < 1`, `tHi ≤ (101/100) * T0_sgl + (1/2) * (M_w / ρMin) ≤ 2^476 << 2^480`!
        have hpow := tier2_pow2_bounds R
        have ⟨_, _, _, _, _, hMwb, hρMinb, _, _, _⟩ := R.hNoOverflow
        have hT0474 := hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hMwρ : R.M_w / R.ρMin ≤ pow2Z 150 := by
          rw [rat_div_le_iff R.hρMinPos]
          have h1 := Rat.mul_le_mul_of_nonneg_left hρMinb (Rat.le_of_lt (pow2Z_pos 150))
          rw [← pow2Z_add] at h1; exact Rat.le_trans hMwb h1
        have htHi476 : f64ValRat tHi ≤ pow2Z 476 := by
          have h1 : (101 / 100) * R.T0_sgl ≤ 2 * pow2Z 474 :=
            rat_mul_le_mul_nn (by grind) (Rat.le_of_lt R.T0_sgl_pos) (by grind) hT0474
          have h2 : (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel ≤ pow2Z 150 := by
            have ha := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hγLt1)
              (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 / 2) (rat_div_nonneg R.hMw R.hρMinPos))
            have hb := rat_div_nonneg R.hMw R.hρMinPos; grind
          have h475 : 2 * pow2Z 474 = pow2Z 475 := by rw [← pow2Z_add_one]; rfl
          have h150 : pow2Z 150 ≤ pow2Z 475 := pow2Z_le_of_le (by omega)
          have h476 : 2 * pow2Z 475 = pow2Z 476 := by rw [← pow2Z_add_one]; rfl
          grind
        have h4u : 4 * u64 ≤ 1 := by
          unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(2 : Nat) by omega)
          rw [pow2Z_neg_eq'' 2 (by omega)] at h; grind
        have h1 : (1 + 4 * u64) * f64ValRat hiT ≤ 2 * pow2Z 476 :=
          rat_mul_le_mul_nn (by have := u64_pos; grind) (by grind) (by grind)
            (Rat.le_trans hhiThi htHi476)
        have h477 : 2 * pow2Z 476 = pow2Z 477 := by rw [← pow2Z_add_one]; rfl
        have he : eta64 ≤ pow2Z 477 := Rat.le_trans eta64_le_pow2Z_z (pow2Z_le_of_le (by omega))
        have h478 : 2 * pow2Z 477 = pow2Z 478 := by rw [← pow2Z_add_one]; rfl
        have h480 := pow2Z_le_of_le (show (478 : Int) ≤ 480 by omega); grind
      -- Half-width + midpoint rounding error `≤ (5.2) * u64 * tHi + 2 * eta64`:
      have hHalfW : (f64ValRat hiT - f64ValRat loT) / 2 + δm ≤
          51 / 10 * u64 * f64ValRat tHi + 2 * eta64 := by
        have h2u : 2 + u64 ≤ 201 / 100 := by
          unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(7 : Nat) by omega)
          rw [pow2Z_neg_eq'' 7 (by omega)] at h; grind
        have hδBd : δm ≤ (201 / 100) * u64 * f64ValRat tHi + eta64 := by
          have hm := Rat.mul_le_mul_of_nonneg_right
            (Rat.mul_le_mul_of_nonneg_right h2u (Rat.le_of_lt u64_pos))
            (by grind : 0 ≤ f64ValRat tHi)
          dsimp only [δm]; grind
        rcases hExit with rfl | hBrk
        · have h52 : f64ValRat tHi / pow2Nat 52 = 2 * u64 * f64ValRat tHi := by
            unfold u64
            have h53 : pow2Z (-53) = 1 / ((2 ^ 53 : Nat) : Rat) := pow2Z_neg_eq'' 53 (by omega)
            have h52' : pow2Nat 52 = ((2 ^ 52 : Nat) : Rat) := pow2Nat_eq_natCast 52
            have hpow2 : ((2 ^ 53 : Nat) : Rat) = 2 * ((2 ^ 52 : Nat) : Rat) := by
              rw [show 2 ^ 53 = 2 * 2 ^ 52 by omega, Rat.natCast_mul]; rfl
            have hne : ((2 ^ 52 : Nat) : Rat) ≠ 0 := by
              have : 0 < ((2 ^ 52 : Nat) : Rat) := by rw [← h52']; exact pow2Nat_pos 52
              grind
            rw [h53, h52', hpow2]; grind
          have huT : 0 ≤ u64 * f64ValRat tHi :=
            Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by grind : 0 ≤ f64ValRat tHi)
          rw [h52] at hwidth; grind
        · rcases hBrk with h1 | h2 | h3
          · rw [rat_abs_le_iff] at hδmHi
            have huT : 0 ≤ u64 * f64ValRat tHi :=
              Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by grind : 0 ≤ f64ValRat tHi)
            grind
          · rw [rat_abs_le_iff] at hδmHi
            have huT : 0 ≤ u64 * f64ValRat tHi :=
              Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by grind : 0 ≤ f64ValRat tHi)
            grind
          · exfalso; have := pow2Z_pos (-400); grind
      have h51tHi : (51 / 10) * u64 * f64ValRat tHi + 2 * eta64 ≤
          (6 * u64 * R.T0_sgl + 4 * eta64) + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel := by
        have hm := Rat.mul_le_mul_of_nonneg_left htHiSmall
          (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 51 / 10) (Rat.le_of_lt u64_pos))
        have h1 : (51 / 10) * (101 / 100) * u64 * R.T0_sgl ≤ 6 * u64 * R.T0_sgl :=
          Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right (by grind)
            (Rat.le_of_lt u64_pos)) (Rat.le_of_lt R.T0_sgl_pos)
        have h2 : (51 / 10) * u64 * ((1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel) ≤
            (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel := by
          have ha : (51 / 10) * u64 ≤ 1 := by
            unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(3 : Nat) by omega)
            rw [pow2Z_neg_eq'' 3 (by omega)] at h; grind
          have hb : 0 ≤ (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel :=
            Rat.mul_nonneg (Rat.mul_nonneg (by grind) (rat_div_nonneg R.hMw R.hρMinPos))
              R.γ_sgl_rel_nonneg
          have hc := Rat.mul_le_mul_of_nonneg_right ha hb; grind
        have := eta64_pos; grind
      refine ⟨htsLo, hts480, ?_⟩
      rw [rat_abs_le_iff] at hδmHi ⊢
      have hT0nn : 0 ≤ R.T0_sgl * R.γ_sgl_rel :=
        Rat.mul_nonneg (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
      have h100nn : 0 ≤ R.T0_sgl / pow2Nat 100 :=
        rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)
      grind
    · exact Or.inr ⟨f64ValRat hiT, htsLeHi, hTiny⟩

/-! ## 2. Closed-Form `uniform_unb` & `zero_in_box ∧ s_norm ≤ gw` Accuracy (`≤ R.ε_sgl`) -/

/-- Shared pure-`Rat` bound on `bEx` when `s_norm ≤ gw` and `sglProxNormSq g Lg β t ≤ S_ex_sq /
ratSq (A_min + gw / t)` (handles both `uniform_unb` and `zero_in_box` when `s_norm ≤ gw`!). -/
private theorem sgl_small_sNorm_bEx_le {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    {Lg aEx bEx : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    (hNormLeS : ∀ t : Rat, 0 < t →
      P.sglProxNormSq gF Lg β t ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
          ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j))) /
          ratSq (R.ρMin + P.gWeight gF / t))
    {sSq : BitVec 64} {sjVec : Fin P.p → BitVec 64}
    (hsSqF : f64IsFinite sSq = true) (hsSqNN : 0 ≤ f64ValRat sSq)
    (hsSqLe : f64ValRat sSq ≤ pow2Z 1020)
    (hsjErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (sjVec j) - ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤
        R.δ_z + u64 * (R.M_z + R.δ_z))
    (hLo : ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat sSq)
    (hHi : f64ValRat sSq ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64))
    (hsNormLeGw : f64ValRat (f64Sqrt sSq) ≤ P.gWeight gF) :
    bEx ≤ 4 * eta64 + R.T0_sgl / pow2Nat 100 + (R.M_w / R.ρMin) * R.γ_sgl_rel := by
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hp2 : 2 ≤ P.p := by omega
  have hpM := P.hp.2
  let sEx : Fin P.p → Rat := fun j =>
    ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
  let S_sq := rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (sEx j))
  have hSnn : 0 ≤ S_sq := rangeSum_nonneg fun j _ _ => ratSq_nonneg _
  have hTopS : S_sq ≤ ratSq ((P.p : Rat) * R.M_z) := by
    have hzBd := (sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).1
    have h1 : S_sq ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq R.M_z := by
      dsimp only [S_sq]; rw [← P.rangeSum_const_eq_size gF]
      refine rangeSum_le fun j _ _ => rat_sq_le_sq_of_abs_le ?_
      rw [rat_abs_of_nn R.M_z_nonneg]
      exact Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j)) (hzBd j)
    have hszP2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ ratSq (P.p : Rat) := by
      have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
      have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
        Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)
      have := Rat.mul_le_mul_of_nonneg_left hp1 (Rat.natCast_nonneg (a := P.p)); unfold ratSq; grind
    have hm := Rat.mul_le_mul_of_nonneg_right hszP2 (ratSq_nonneg R.M_z)
    have heq : ratSq (P.p : Rat) * ratSq R.M_z = ratSq ((P.p : Rat) * R.M_z) := by
      unfold ratSq; grind
    grind
  obtain ⟨sLo, sHi, hsLo0, hsLoHi, hsHiTop, hsDiff, hsLoSq, hsHiSq⟩ :=
    sgl_ratSqrtBracket_exists hSnn (Rat.mul_nonneg Rat.natCast_nonneg R.M_z_nonneg) hTopS 1600
  have heSnn : 0 ≤ R.δ_z + u64 * (R.M_z + R.δ_z) := by
    have := R.δ_z_nonneg; have := R.M_z_nonneg
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by grind : 0 ≤ R.M_z + R.δ_z); grind
  have hsq := sgl_sqrt_sumSq_bounds hp2 hpM hg01 hg1p hsSqF hsSqNN hsSqLe heSnn hsjErr hLo hHi
  rcases hsq with ⟨hrtF, hrtNN, _, hDn⟩
  -- `sLo ≤ (1 + 6 p u64) * gw + sz * eS` (using No-Eta if `s_norm ≥ 2^-450` or `gw ≥ 2^-50`):
  have hsLoLe : sLo ≤ (1 + 6 * (P.p : Rat) * u64) * P.gWeight gF +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) := by
    by_cases hbig : pow2Z (-450) ≤ f64ValRat (f64Sqrt sSq)
    · have h1 := (hDn sLo hsLo0 hsLoSq).2 hbig
      have h2 := Rat.mul_le_mul_of_nonneg_left hsNormLeGw
        (show 0 ≤ 1 + 6 * (P.p : Rat) * u64 by
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos); grind)
      grind
    · have h1 := (hDn sLo hsLo0 hsLoSq).1
      have hgw50 : pow2Z (-50) ≤ P.gWeight gF :=
        Rat.le_trans R.hNoOverflow.2.2.2.2.2.2.2.1 (R.hgwLo gF hkind hgwPos)
      have hsmall : (1 + 4 * (P.p : Rat) * u64) * f64ValRat (f64Sqrt sSq) + pow2Z (-520) ≤
          (1 + 6 * (P.p : Rat) * u64) * P.gWeight gF := by
        have h4pu : (1 + 4 * (P.p : Rat) * u64) * f64ValRat (f64Sqrt sSq) ≤ 2 * pow2Z (-450) := by
          have hp20 := dim_le_pow2Z20_z hpM
          have hpu := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos) hp20
            u64_le_pow2Z_z (c := -33) (by omega)
          have h4 := pow2Z_le_of_le (show (-33 : Int) ≤ -(3 : Nat) by omega)
          rw [pow2Z_neg_eq'' 3 (by omega)] at h4
          exact rat_mul_le_mul_nn
            (show 0 ≤ 1 + 4 * (P.p : Rat) * u64 by
              have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos); grind)
            hrtNN (by grind) (by grind)
        have h520 : pow2Z (-520) ≤ pow2Z (-450) := pow2Z_le_of_le (by omega)
        have h3 : 2 * pow2Z (-450) + pow2Z (-450) ≤ pow2Z (-50) := by
          have h448 : 4 * pow2Z (-450) = pow2Z (-448) := by
            rw [show (-448 : Int) = -450 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
          have hlt := pow2Z_le_of_le (show (-448 : Int) ≤ -50 by omega)
          have := pow2Z_pos (-450); grind
        have hgwGe : P.gWeight gF ≤ (1 + 6 * (P.p : Rat) * u64) * P.gWeight gF := by
          have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6)
            (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt u64_pos)) (Rat.le_of_lt hgwPos); grind
        grind
      grind
  -- Bound `aEx ≤ (sHi - gw) / ρMin` when `0 < aEx`!
  have haLe : aEx ≤ (sHi - sLo) / R.ρMin +
      (6 * (P.p : Rat) * u64 * P.gWeight gF +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z))) / R.ρMin := by
    by_cases haP : 0 < aEx
    · have haSq := haOk haP
      have hN := hNormLeS aEx haP
      have hdenPos : 0 < R.ρMin + P.gWeight gF / aEx := by
        have := rat_div_pos hgwPos haP; have := R.hρMinPos; grind
      have hSdiv : S_sq / ratSq (R.ρMin + P.gWeight gF / aEx) ≤
          ratSq (sHi / (R.ρMin + P.gWeight gF / aEx)) := by
        have h1 := rat_div_le_div_of_nonneg_right hsHiSq
          (show 0 < ratSq (R.ρMin + P.gWeight gF / aEx) from rat_mul_pos hdenPos hdenPos)
        have hne : R.ρMin + P.gWeight gF / aEx ≠ 0 := by grind
        rw [ratSq_div sHi (R.ρMin + P.gWeight gF / aEx) hne] at h1
        exact h1
      have haLeFrac : aEx ≤ sHi / (R.ρMin + P.gWeight gF / aEx) :=
        rat_le_of_sq_le ha0 (rat_div_nonneg (Rat.le_trans hsLo0 hsLoHi) hdenPos)
          (Rat.le_trans (Rat.le_of_lt haSq) (Rat.le_trans hN hSdiv))
      rw [rat_le_div_iff hdenPos] at haLeFrac
      have : aEx ≠ 0 := by grind
      have halg : aEx * (R.ρMin + P.gWeight gF / aEx) = aEx * R.ρMin + P.gWeight gF := by grind
      rw [halg] at haLeFrac
      have hdiff1 : aEx * R.ρMin ≤ (sHi - sLo) +
          (6 * (P.p : Rat) * u64 * P.gWeight gF +
            ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z))) := by grind
      have hdiv := rat_div_le_div_of_nonneg_right hdiff1 R.hρMinPos
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      have hL : aEx * R.ρMin / R.ρMin = aEx := by grind
      have hR : ((sHi - sLo) + (6 * (P.p : Rat) * u64 * P.gWeight gF +
            ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)))) / R.ρMin =
          (sHi - sLo) / R.ρMin + (6 * (P.p : Rat) * u64 * P.gWeight gF +
            ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z))) / R.ρMin := by
        grind
      rw [hL, hR] at hdiv; exact hdiv
    · have haZ : aEx = 0 := by grind
      rw [haZ]
      have h1 := rat_div_nonneg (by grind : 0 ≤ sHi - sLo) R.hρMinPos
      have h2 := rat_div_nonneg
        (show 0 ≤ 6 * (P.p : Rat) * u64 * P.gWeight gF +
            ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) by
          have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6)
            (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt u64_pos)) (Rat.le_of_lt hgwPos)
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)) heSnn; grind)
        R.hρMinPos
      grind
  -- Bound `(sHi - sLo) / ρMin ≤ eta64` (`p * M_z / (2^1600 * ρMin) ≤ 2^-1128 < eta64`).
  have hsDiffLe : (sHi - sLo) / R.ρMin ≤ eta64 := by
    rw [hsDiff, rat_div_le_iff R.hρMinPos]
    have hpow := tier2_pow2_bounds R
    have hp20 := dim_le_pow2Z20_z hpM
    have hMz402 := hpow.2.2.2.2.2.1
    have hρMinb := R.hNoOverflow.2.2.2.2.2.2.1
    have hpMz : (P.p : Rat) * R.M_z ≤ pow2Z 422 :=
      pow2Z_mul_le_z Rat.natCast_nonneg R.M_z_nonneg hp20 hMz402 (c := 422) (by omega)
    have hdiv1 := rat_div_le_div_of_nonneg_right hpMz (pow2Nat_pos 1600)
    have hdiv2 := pow2Z_div_pow2Nat_le 422 1600 (-1125) (by omega)
    have hηρ : pow2Z (-1125) ≤ eta64 * R.ρMin := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hρMinb (Rat.le_of_lt eta64_pos)
      have h2 : eta64 * pow2Z (-50) = pow2Z (-1125) := by unfold eta64; rw [← pow2Z_add]; rfl
      grind
    exact Rat.le_trans hdiv1 (Rat.le_trans hdiv2 hηρ)
  -- Bound the remaining term by `(R.M_w / R.ρMin) * R.γ_sgl_rel`:
  have hMainLe : (6 * (P.p : Rat) * u64 * P.gWeight gF +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z))) / R.ρMin ≤
      (R.M_w / R.ρMin) * R.γ_sgl_rel := by
    have h1 : 6 * (P.p : Rat) * u64 * P.gWeight gF / R.ρMin ≤
        (R.M_w / R.ρMin) * (16 * (P.p : Rat) * u64) := by
      have hm := rat_div_le_div_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_left (R.hgwHi gF)
          (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6)
            (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt u64_pos))) R.hρMinPos
      have h6le16 := Rat.mul_le_mul_of_nonneg_left
        (Rat.mul_le_mul_of_nonneg_right
          (Rat.mul_le_mul_of_nonneg_right (by decide : (6 : Rat) ≤ 16)
            (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt u64_pos))
        (rat_div_nonneg R.hMw R.hρMinPos)
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      grind
    have hwMinLeMw : R.wMin ≤ R.M_w := Rat.le_trans (R.hgwLo gF hkind hgwPos) (R.hgwHi gF)
    have h2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) / R.ρMin ≤
        (R.M_w / R.ρMin) * ((4 * (P.p : Rat) *
          (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin) := by
      have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
        Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)
      have hnum : R.δ_z + u64 * (R.M_z + R.δ_z) ≤
          R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64) := by
        have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 15) (Rat.le_of_lt u64_pos))
          (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z)
        have := Rat.mul_nonneg (Rat.le_of_lt (pow2Z_pos 400))
          (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
        grind
      have hprod := rat_mul_le_mul_nn Rat.natCast_nonneg heSnn hszLeP hnum
      have h4p : (P.p : Rat) * (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) ≤
          4 * (P.p : Rat) * (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) := by
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_trans heSnn hnum); grind
      have hdiv1 := rat_div_le_div_of_nonneg_right (Rat.le_trans hprod h4p) R.hρMinPos
      have h1w : 1 ≤ R.M_w / R.wMin := by
        have h := rat_div_le_div_of_nonneg_right hwMinLeMw R.hwMinPos
        have : R.wMin ≠ 0 := by have := R.hwMinPos; grind
        rwa [show R.wMin / R.wMin = 1 by grind] at h
      have hm := Rat.mul_le_mul_of_nonneg_left h1w
        (rat_div_nonneg (Rat.mul_nonneg
          (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.natCast_nonneg (a := P.p)))
          (Rat.le_trans heSnn hnum)) R.hρMinPos)
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      have : R.wMin ≠ 0 := by have := R.hwMinPos; grind
      grind
    have hsplit : (6 * (P.p : Rat) * u64 * P.gWeight gF +
          ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z))) / R.ρMin =
        6 * (P.p : Rat) * u64 * P.gWeight gF / R.ρMin +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) / R.ρMin := by
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      grind
    rw [hsplit]; unfold Tier2BlockRegime.γ_sgl_rel; grind
  have := eta64_pos; grind

/-- Discharges `zero_in_box = true ∧ s_norm ≤ gw` (`t_star = 0`, `nb_j = 0`):
`|0 - P.sglProxCoord gF Lg β j bEx| ≤ R.ε_sgl`! -/
public theorem sgl_zeroBox_coord_err_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    {Lg aEx bEx : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hZeroBox : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      loSat (P.lo j) 0 ∧ hiSat (P.hi j) 0)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    {sSq : BitVec 64} {sjVec : Fin P.p → BitVec 64}
    (hsSqF : f64IsFinite sSq = true) (hsSqNN : 0 ≤ f64ValRat sSq)
    (hsSqLe : f64ValRat sSq ≤ pow2Z 1020)
    (hsjErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (sjVec j) - ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤
        R.δ_z + u64 * (R.M_z + R.δ_z))
    (hLo : ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat sSq)
    (hHi : f64ValRat sSq ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64))
    (hsNormLeGw : f64ValRat (f64Sqrt sSq) ≤ P.gWeight gF)
    (j : Fin P.p) (hj0 : P.g0 gF ≤ j.val) (hj1 : j.val < P.g1 gF) :
    optClamp (P.lo j) (P.hi j) 0 = 0 ∧
    (0 - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl := by
  have hcl0 : optClamp (P.lo j) (P.hi j) 0 = 0 :=
    optClamp_eq_self (hZeroBox j hj0 hj1).1 (hZeroBox j hj0 hj1).2
  refine ⟨hcl0, ?_⟩
  have hNormLeS : ∀ t : Rat, 0 < t →
      P.sglProxNormSq gF Lg β t ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k))) /
          ratSq (R.ρMin + P.gWeight gF / t) := by
    intro t ht
    have hdenPos : 0 < R.ρMin + P.gWeight gF / t := by
      have := rat_div_pos hgwPos ht; have := R.hρMinPos; grind
    have hpull : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k))) /
          ratSq (R.ρMin + P.gWeight gF / t) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k) /
            (R.ρMin + P.gWeight gF / t))) := by
      have : R.ρMin + P.gWeight gF / t ≠ 0 := by grind
      have heq : ∀ x : Rat, x / ratSq (R.ρMin + P.gWeight gF / t) =
          (1 / ratSq (R.ρMin + P.gWeight gF / t)) * x := fun _ => by grind
      rw [heq]; unfold rangeSum; rw [← finSum_mul_left]
      refine finSum_congr fun k => ?_
      by_cases hr : P.g0 gF ≤ k.val ∧ k.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]; unfold ratSq; grind
      · simp only [hr, ↓reduceIte]; grind
    rw [hpull]
    refine rangeSum_le fun k hk0 hk1 => rat_sq_le_sq_of_abs_le ?_
    unfold UnifiedProb.sglProxCoord
    have hcl := optClamp_abs_le_of_zero_in_box (P.hbox k) (hZeroBox k hk0 hk1)
      (u := ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k) /
        (Lg + P.rho k + P.gWeight gF / t))
    have hdk : R.ρMin + P.gWeight gF / t ≤ Lg + P.rho k + P.gWeight gF / t := by
      have := R.hrhoLo k; grind
    have hdkPos : 0 < Lg + P.rho k + P.gWeight gF / t := by grind
    have habsD : ∀ (s d : Rat), 0 < d → (s / d).abs = s.abs / d := fun s d hd => by
      have hm := rat_abs_mul (s / d) d
      have : d ≠ 0 := by grind
      rw [rat_abs_of_nn (Rat.le_of_lt hd), show s / d * d = s by grind] at hm; grind
    rw [habsD _ _ hdkPos] at hcl; rw [habsD _ _ hdenPos]
    have hinv := rat_one_div_le_one_div hdenPos hdk
    have hm := Rat.mul_le_mul_of_nonneg_left hinv
      (rat_abs_nonneg (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k)))
    have he : ∀ x y : Rat, x * (1 / y) = x / y := fun _ _ => by grind
    rw [he, he] at hm; exact Rat.le_trans hcl hm
  have hbLe := sgl_small_sNorm_bEx_le R gF hkind hgwPos hsz2 hLgNN hLgLe hBox hβBd ha0 hdiff haOk
    hNormLeS hsSqF hsSqNN hsSqLe hsjErr hLo hHi hsNormLeGw
  have hbPos : 0 < bEx := by grind
  have hwLe : (P.sglProxCoord gF Lg β j bEx).abs ≤ (R.M_z / R.wMin) * bEx := by
    unfold UnifiedProb.sglProxCoord
    have hcl := optClamp_abs_le_of_zero_in_box (P.hbox j) (hZeroBox j hj0 hj1)
      (u := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) /
        (Lg + P.rho j + P.gWeight gF / bEx))
    have hgwLo := R.hgwLo gF hkind hgwPos
    have hdGe : R.wMin / bEx ≤ Lg + P.rho j + P.gWeight gF / bEx := by
      have h1 := rat_div_le_div_of_nonneg_right hgwLo hbPos
      have := R.hrhoLo j; have := R.hρMinPos; grind
    have hdPos : 0 < Lg + P.rho j + P.gWeight gF / bEx := by
      have := rat_div_pos R.hwMinPos hbPos; grind
    have habsD : ∀ (s d : Rat), 0 < d → (s / d).abs = s.abs / d := fun s d hd => by
      have hm := rat_abs_mul (s / d) d
      have : d ≠ 0 := by grind
      rw [rat_abs_of_nn (Rat.le_of_lt hd), show s / d * d = s by grind] at hm; grind
    rw [habsD _ _ hdPos] at hcl
    have hsLe : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤ R.M_z :=
      Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j))
        ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).1 j)
    have hinv := rat_one_div_le_one_div (rat_div_pos R.hwMinPos hbPos) hdGe
    have hm1 := rat_div_le_div_of_nonneg_right hsLe hdPos
    have hm2 := Rat.mul_le_mul_of_nonneg_left hinv R.M_z_nonneg
    have : Lg + P.rho j + P.gWeight gF / bEx ≠ 0 := by grind
    have : R.wMin ≠ 0 := by have := R.hwMinPos; grind
    have : bEx ≠ 0 := by grind
    have he1 : R.M_z * (1 / (Lg + P.rho j + P.gWeight gF / bEx)) =
        R.M_z / (Lg + P.rho j + P.gWeight gF / bEx) := by grind
    have he2 : R.M_z * (1 / (R.wMin / bEx)) = (R.M_z / R.wMin) * bEx := by grind
    grind
  rw [show (0 : Rat) - P.sglProxCoord gF Lg β j bEx = -(P.sglProxCoord gF Lg β j bEx) by grind,
    rat_abs_neg]
  have hm := Rat.mul_le_mul_of_nonneg_left hbLe (rat_div_nonneg R.M_z_nonneg R.hwMinPos)
  have h1 : 4 * eta64 + R.T0_sgl / pow2Nat 100 + (R.M_w / R.ρMin) * R.γ_sgl_rel ≤
      (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
      (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) (Rat.le_of_lt u64_pos))
      (Rat.le_of_lt R.T0_sgl_pos)
    have := Rat.mul_nonneg (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg; grind
  have hm2 := Rat.mul_le_mul_of_nonneg_left h1 (rat_div_nonneg R.M_z_nonneg R.hwMinPos)
  have htail : 0 ≤ R.ε_elit + R.T0_sgl * R.γ_sgl_rel +
      (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) := by
    have := R.ε_elit_nonneg
    have := Rat.mul_nonneg (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
    have := rat_div_nonneg (show 0 ≤ R.δ_z + 16 * u64 * (R.M_z + R.δ_z) by
      have := R.δ_z_nonneg; have := R.M_z_nonneg
      have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16) (Rat.le_of_lt u64_pos))
        (by grind : 0 ≤ R.M_z + R.δ_z); grind) R.hρMinPos
    have := pow2Z_pos (-330); grind
  unfold Tier2BlockRegime.ε_sgl; grind


/-- Pure IEEE-754 accuracy for `scale = (1.0 - gw / s_norm) / (Lg + rho0)` when `s_norm > gw`. -/
private theorem sgl_unb_scale_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF)
    {LgW gwW rho0W sNorm : BitVec 64} {Lg rho0 : Rat}
    (hLgF : f64IsFinite LgW = true) (hLgV : f64ValRat LgW = Lg)
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (hrho0F : f64IsFinite rho0W = true) (hrho0V : f64ValRat rho0W = rho0)
    (hρ0Lo : R.ρMin ≤ rho0) (hρ0Hi : rho0 ≤ R.M_ρ)
    (hsNormF : f64IsFinite sNorm = true) (hGtR : P.gWeight gF < f64ValRat sNorm) :
    let q := f64Div gwW sNorm
    let num := f64Sub 0x3FF0000000000000#64 q
    let den := f64Add LgW rho0W
    let sc := f64Div num den
    let scEx := (1 - P.gWeight gF / f64ValRat sNorm) / (Lg + rho0)
    (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d sNorm)).isNaN = false ∧
    (UnpackedFloat.sub .binary64 (unpackFloat .d 0x3FF0000000000000#64)
      (unpackFloat .d q)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rho0W)).isNaN = false ∧
    (UnpackedFloat.div .binary64 (unpackFloat .d num) (unpackFloat .d den)).isNaN = false ∧
    f64IsFinite sc = true ∧
    (f64ValRat sc - scEx).abs ≤ 7 * u64 / (Lg + rho0) + eta64 ∧
    (f64ValRat sc).abs ≤ (1 + 8 * u64) / (Lg + rho0) := by
  intro q num den sc scEx
  have hApos : 0 < Lg + rho0 := by have := R.hρMinPos; grind
  have hsNormPos : 0 < f64ValRat sNorm := by grind
  have hsNormNe : f64ValRat sNorm ≠ 0 := by grind
  have ⟨hqNN, hqNO⟩ := fdiv_nearestOrOverflow hgwF hsNormF hsNormNe
  have hqValLe1 : P.gWeight gF / f64ValRat sNorm ≤ 1 := by rw [rat_div_le_iff hsNormPos]; grind
  have hqValNN : 0 ≤ P.gWeight gF / f64ValRat sNorm :=
    rat_div_nonneg (Rat.le_of_lt hgwPos) hsNormPos
  have hqF : f64IsFinite q = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hqNO ?_
    rw [hgwV, rat_abs_of_nn hqValNN]
    exact pow2Z_le_lt_maxFinP_z (by rw [pow2Z_zero]; exact hqValLe1) (by omega)
  have hqMix := fdiv_mixedRnErr hgwF hsNormF hsNormNe hqF
  unfold MixedRnErr at hqMix; rw [hgwV, rat_abs_of_nn hqValNN] at hqMix
  have heU : eta64 ≤ (1 / 4) * u64 := by
    unfold eta64 u64; have := pow2Z_le_of_le (show (-1075 : Int) ≤ -55 by omega)
    have h53 : (1 / 4 : Rat) * pow2Z (-53) = pow2Z (-55) := by
      rw [show (-53 : Int) = -55 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
    grind
  have hqErr : (f64ValRat q - P.gWeight gF / f64ValRat sNorm).abs ≤ u64 + eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hqValLe1 (Rat.le_of_lt u64_pos); grind
  have ⟨hnumNN, hnumNO⟩ := fsub_nearestOrOverflow f64IsFinite_one_sgl hqF
  have hnumF : f64IsFinite num = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hnumNO ?_
    rw [f64ValRat_one_sgl]
    have hqAbs : (f64ValRat q).abs ≤ 2 := by
      have ht := rat_abs_add_le (f64ValRat q - P.gWeight gF / f64ValRat sNorm)
        (P.gWeight gF / f64ValRat sNorm)
      rw [show f64ValRat q - P.gWeight gF / f64ValRat sNorm + P.gWeight gF / f64ValRat sNorm =
            f64ValRat q by grind, rat_abs_of_nn hqValNN] at ht
      have := u64_le_half_z; grind
    have htri := rat_abs_add_le (1 : Rat) (-f64ValRat q)
    rw [show (1 : Rat) + -f64ValRat q = 1 - f64ValRat q by grind,
      rat_abs_neg, show (1 : Rat).abs = 1 by decide] at htri
    exact pow2Z_le_lt_maxFinP_z (Rat.le_trans (by grind : (1 - f64ValRat q).abs ≤ 3)
      (by rw [pow2Z_nat_eq 2]; decide)) (by omega)
  have hnumRel := fsub_exact_subnormal_relErr f64IsFinite_one_sgl hqF hnumF
  rw [f64ValRat_one_sgl] at hnumRel
  have hnumErr : (f64ValRat num - (1 - P.gWeight gF / f64ValRat sNorm)).abs ≤ 3 * u64 := by
    have htri1 := rat_abs_add_le (f64ValRat num - (1 - f64ValRat q))
      ((1 - f64ValRat q) - (1 - P.gWeight gF / f64ValRat sNorm))
    rw [show f64ValRat num - (1 - f64ValRat q) +
          ((1 - f64ValRat q) - (1 - P.gWeight gF / f64ValRat sNorm)) =
        f64ValRat num - (1 - P.gWeight gF / f64ValRat sNorm) by grind,
      show (1 - f64ValRat q) - (1 - P.gWeight gF / f64ValRat sNorm) =
        -(f64ValRat q - P.gWeight gF / f64ValRat sNorm) by grind, rat_abs_neg] at htri1
    have h1mAbs : (1 - f64ValRat q).abs ≤ 3 / 2 := by
      have ht := rat_abs_add_le (1 - P.gWeight gF / f64ValRat sNorm)
        (-(f64ValRat q - P.gWeight gF / f64ValRat sNorm))
      rw [show 1 - P.gWeight gF / f64ValRat sNorm +
            -(f64ValRat q - P.gWeight gF / f64ValRat sNorm) = 1 - f64ValRat q by grind,
        rat_abs_neg, rat_abs_of_nn (by grind : 0 ≤ 1 - P.gWeight gF / f64ValRat sNorm)] at ht
      have hu4 : u64 ≤ 1 / 4 := by
        unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(2 : Nat) by omega)
        rw [pow2Z_neg_eq'' 2 (by omega)] at h; grind
      grind
    have hm := Rat.mul_le_mul_of_nonneg_left h1mAbs (Rat.le_of_lt u64_pos)
    have := u64_pos; grind
  have ⟨hdenNN, hdenNO⟩ := fadd_nearestOrOverflow hLgF hrho0F
  have hdenF : f64IsFinite den = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hdenNO ?_
    rw [hLgV, hrho0V, rat_abs_of_nn (Rat.le_of_lt hApos)]
    have ⟨_, _, _, _, hMρb, _, _, _, hLmaxb, _⟩ := R.hNoOverflow
    have hsum := pow2Z_sum_le_z hLmaxb hMρb (k := 300) (c := 301) (by omega) (by omega) (by omega)
    exact pow2Z_le_lt_maxFinP_z (by grind : Lg + rho0 ≤ pow2Z 301) (by omega)
  have hdenRel := fadd_exact_subnormal_relErr hLgF hrho0F hdenF
  rw [hLgV, hrho0V, rat_abs_of_nn (Rat.le_of_lt hApos)] at hdenRel
  have hdenLo : (1 - u64) * (Lg + rho0) ≤ f64ValRat den := by rw [rat_abs_le_iff] at hdenRel; grind
  have hdenPos : 0 < f64ValRat den := by
    have := rat_mul_pos (show 0 < 1 - u64 by have := u64_le_half_z; grind) hApos; grind
  have hdenNe : f64ValRat den ≠ 0 := by grind
  have ⟨hscNN, hscNO⟩ := fdiv_nearestOrOverflow hnumF hdenF hdenNe
  have hnumAbs : (f64ValRat num).abs ≤ 1 + 3 * u64 := by
    have ht := rat_abs_add_le (f64ValRat num - (1 - P.gWeight gF / f64ValRat sNorm))
      (1 - P.gWeight gF / f64ValRat sNorm)
    rw [show f64ValRat num - (1 - P.gWeight gF / f64ValRat sNorm) +
          (1 - P.gWeight gF / f64ValRat sNorm) = f64ValRat num by grind,
      rat_abs_of_nn (by grind : 0 ≤ 1 - P.gWeight gF / f64ValRat sNorm)] at ht
    grind
  have h6u : 6 * u64 ≤ 1 := by
    unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(3 : Nat) by omega)
    rw [pow2Z_neg_eq'' 3 (by omega)] at h; grind
  have hinvDen := rat_one_div_le_one_div
    (rat_mul_pos (show 0 < 1 - u64 by have := u64_le_half_z; grind) hApos) hdenLo
  have h1u : 1 / (1 - u64) ≤ 1 + 2 * u64 := by
    have hp : 0 < 1 - u64 := by have := u64_le_half_z; grind
    rw [rat_div_le_iff hp]
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos)
      (by have := u64_le_half_z; grind : 0 ≤ 1 - 2 * u64)
    grind
  have hscDivAbs : (f64ValRat num / f64ValRat den).abs ≤ (1 + 6 * u64) / (Lg + rho0) := by
    have hm := rat_abs_mul (f64ValRat num / f64ValRat den) (f64ValRat den)
    rw [rat_abs_of_nn (Rat.le_of_lt hdenPos),
      show f64ValRat num / f64ValRat den * f64ValRat den = f64ValRat num by grind] at hm
    have hm' : (f64ValRat num / f64ValRat den).abs = (f64ValRat num).abs / f64ValRat den := by grind
    have h1 := rat_div_le_div_of_nonneg_right hnumAbs hdenPos
    have hprod : (1 + 3 * u64) * (1 + 2 * u64) ≤ 1 + 6 * u64 := by
      have := Rat.mul_le_mul_of_nonneg_right h6u (Rat.le_of_lt u64_pos); grind
    have h2 := Rat.mul_le_mul_of_nonneg_left hinvDen (by have := u64_pos; grind : 0 ≤ 1 + 3 * u64)
    have h3 := Rat.mul_le_mul_of_nonneg_right h1u (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hApos)
    have h4 := Rat.mul_le_mul_of_nonneg_left h3 (by have := u64_pos; grind : 0 ≤ 1 + 3 * u64)
    have h5 := rat_div_le_div_of_nonneg_right hprod hApos
    have : 1 - u64 ≠ 0 := by have := u64_le_half_z; grind
    have : Lg + rho0 ≠ 0 := by grind
    have he1 : (1 + 3 * u64) * (1 / f64ValRat den) = (1 + 3 * u64) / f64ValRat den := by grind
    have he2 : (1 + 3 * u64) * (1 / ((1 - u64) * (Lg + rho0))) =
        (1 + 3 * u64) * (1 / (1 - u64) * (1 / (Lg + rho0))) := by grind
    have he3 : (1 + 3 * u64) * ((1 + 2 * u64) * (1 / (Lg + rho0))) =
        ((1 + 3 * u64) * (1 + 2 * u64)) / (Lg + rho0) := by grind
    grind
  have hscF : f64IsFinite sc = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hscNO ?_
    have hρ50 := R.hNoOverflow.2.2.2.2.2.2.1
    have h1 : (1 + 6 * u64) / (Lg + rho0) ≤ pow2Z 51 := by
      rw [rat_div_le_iff hApos]
      have ha := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hρ50 (by grind : R.ρMin ≤ Lg + rho0))
        (Rat.le_of_lt (pow2Z_pos 51))
      rw [← pow2Z_add, show (51 : Int) + -50 = (1 : Nat) by omega, pow2Z_nat_eq 1] at ha; grind
    exact pow2Z_le_lt_maxFinP_z (Rat.le_trans hscDivAbs h1) (by omega)
  have hscMix := fdiv_mixedRnErr hnumF hdenF hdenNe hscF
  unfold MixedRnErr at hscMix
  have hscErr : (f64ValRat sc - scEx).abs ≤ 7 * u64 / (Lg + rho0) + eta64 := by
    have htri := rat_abs_add_le (f64ValRat sc - f64ValRat num / f64ValRat den)
      (f64ValRat num / f64ValRat den - scEx)
    rw [show f64ValRat sc - f64ValRat num / f64ValRat den + (f64ValRat num / f64ValRat den - scEx) =
          f64ValRat sc - scEx by grind] at htri
    have hqDiff : (f64ValRat num / f64ValRat den - scEx).abs ≤ 5 * u64 / (Lg + rho0) := by
      have hde : f64ValRat num / f64ValRat den - scEx =
          (f64ValRat num - (1 - P.gWeight gF / f64ValRat sNorm)) / f64ValRat den +
          (1 - P.gWeight gF / f64ValRat sNorm) * ((Lg + rho0) - f64ValRat den) /
            (f64ValRat den * (Lg + rho0)) := by
        have : Lg + rho0 ≠ 0 := by grind
        dsimp only [scEx]; grind
      rw [hde]
      have ht := rat_abs_add_le
        ((f64ValRat num - (1 - P.gWeight gF / f64ValRat sNorm)) / f64ValRat den)
        ((1 - P.gWeight gF / f64ValRat sNorm) * ((Lg + rho0) - f64ValRat den) /
          (f64ValRat den * (Lg + rho0)))
      have habsD : ∀ (a d : Rat), 0 < d → (a / d).abs = a.abs / d := fun a d hd => by
        have hm := rat_abs_mul (a / d) d; have : d ≠ 0 := by grind
        rw [rat_abs_of_nn (Rat.le_of_lt hd), show a / d * d = a by grind] at hm; grind
      rw [habsD _ _ hdenPos, habsD _ _ (rat_mul_pos hdenPos hApos), rat_abs_mul,
        rat_abs_of_nn (by grind : 0 ≤ 1 - P.gWeight gF / f64ValRat sNorm),
        show ((Lg + rho0) - f64ValRat den).abs = (f64ValRat den - (Lg + rho0)).abs by
          rw [← rat_abs_neg]; congr 1; grind] at ht
      have h1 := rat_div_le_div_of_nonneg_right hnumErr hdenPos
      have h2a := rat_mul_le_mul_nn (by grind : 0 ≤ 1 - P.gWeight gF / f64ValRat sNorm)
        (rat_abs_nonneg _) (by grind : 1 - P.gWeight gF / f64ValRat sNorm ≤ 1) hdenRel
      have h2 := rat_div_le_div_of_nonneg_right h2a (rat_mul_pos hdenPos hApos)
      have h2c : 1 * (u64 * (Lg + rho0)) / (f64ValRat den * (Lg + rho0)) = u64 / f64ValRat den := by
        have : Lg + rho0 ≠ 0 := by grind
        grind
      rw [h2c] at h2
      have hsum : 3 * u64 / f64ValRat den + u64 / f64ValRat den = 4 * u64 / f64ValRat den := by
        grind
      have h4inv : 4 * u64 / f64ValRat den ≤ 5 * u64 / (Lg + rho0) := by
        have h41 : 4 / (1 - u64) ≤ 5 := by
          have hp : 0 < 1 - u64 := by have := u64_le_half_z; grind
          rw [rat_div_le_iff hp]; grind
        have hm := Rat.mul_le_mul_of_nonneg_left hinvDen (by have := u64_pos; grind : 0 ≤ 4 * u64)
        have hm2 := Rat.mul_le_mul_of_nonneg_right h41 (rat_div_nonneg (Rat.le_of_lt u64_pos) hApos)
        have : 1 - u64 ≠ 0 := by have := u64_le_half_z; grind
        have : Lg + rho0 ≠ 0 := by grind
        have he1 : 4 * u64 * (1 / f64ValRat den) = 4 * u64 / f64ValRat den := by grind
        have he2 : 4 * u64 * (1 / ((1 - u64) * (Lg + rho0))) =
            4 / (1 - u64) * (u64 / (Lg + rho0)) := by grind
        have he3 : 5 * (u64 / (Lg + rho0)) = 5 * u64 / (Lg + rho0) := by grind
        grind
      grind
    have hmU := Rat.mul_le_mul_of_nonneg_left hscDivAbs (Rat.le_of_lt u64_pos)
    have hu2 : u64 * ((1 + 6 * u64) / (Lg + rho0)) ≤ 2 * u64 / (Lg + rho0) := by
      have h1 := rat_div_le_div_of_nonneg_right (by grind : 1 + 6 * u64 ≤ 2) hApos
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt u64_pos)
      have : Lg + rho0 ≠ 0 := by grind
      have he1 : u64 * (2 / (Lg + rho0)) = 2 * u64 / (Lg + rho0) := by grind
      grind
    grind
  have hscAbs : (f64ValRat sc).abs ≤ (1 + 8 * u64) / (Lg + rho0) := by
    have hscExNN : 0 ≤ scEx := rat_div_nonneg (by grind) hApos
    have hscExLe : scEx ≤ 1 / (Lg + rho0) := rat_div_le_div_of_nonneg_right (by grind) hApos
    have ht := rat_abs_add_le (f64ValRat sc - scEx) scEx
    rw [show f64ValRat sc - scEx + scEx = f64ValRat sc by grind, rat_abs_of_nn hscExNN] at ht
    have hetaU : eta64 ≤ u64 / (Lg + rho0) := by
      rw [rat_le_div_iff hApos]
      have ⟨_, _, _, _, hMρb, _, _, _, hLmaxb, _⟩ := R.hNoOverflow
      have h301 := pow2Z_sum_le_z hLmaxb hMρb (k := 300) (c := 301) (by omega) (by omega) (by omega)
      have hm := Rat.mul_le_mul_of_nonneg_left
        (by grind : Lg + rho0 ≤ pow2Z 301) (Rat.le_of_lt eta64_pos)
      have h1 : eta64 * pow2Z 301 = pow2Z (-774) := by unfold eta64; rw [← pow2Z_add]; rfl
      have h2 : pow2Z (-774) ≤ u64 := by unfold u64; exact pow2Z_le_of_le (by omega)
      grind
    have hsum : 1 / (Lg + rho0) + 7 * u64 / (Lg + rho0) + u64 / (Lg + rho0) =
        (1 + 8 * u64) / (Lg + rho0) := by
      have : Lg + rho0 ≠ 0 := by grind
      grind
    grind
  exact ⟨hqNN, hnumNN, hdenNN, hscNN, hscF, hscErr, hscAbs⟩

/-- Pure radius closeness `|(s_norm - gw) / (Lg + rho0) - bEx|` for `uniform_unb` when
`s_norm > gw` and `R.γ_sgl_rel < 1`. -/
private theorem sgl_unb_tFl_diff_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    {Lg rho0 aEx bEx : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hρ0Lo : R.ρMin ≤ rho0)
    (hUnb : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      P.rho j = rho0 ∧ P.lo j = none ∧ P.hi j = none)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (hbOk : P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    {sSq : BitVec 64} {sjVec : Fin P.p → BitVec 64}
    (hsSqF : f64IsFinite sSq = true) (hsSqNN : 0 ≤ f64ValRat sSq)
    (hsSqLe : f64ValRat sSq ≤ pow2Z 1020)
    (hsjErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (sjVec j) - ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤
        R.δ_z + u64 * (R.M_z + R.δ_z))
    (hLo : ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat sSq)
    (hHi : f64ValRat sSq ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64))
    (hGtR : P.gWeight gF < f64ValRat (f64Sqrt sSq)) (hγLt1 : R.γ_sgl_rel < 1) :
    ((f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0) - bEx).abs ≤
      eta64 + R.T0_sgl / pow2Nat 100 + (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hp2 : 2 ≤ P.p := by omega
  have hpM := P.hp.2
  have hApos : 0 < Lg + rho0 := by have := R.hρMinPos; grind
  have heSnn : 0 ≤ R.δ_z + u64 * (R.M_z + R.δ_z) := by
    have := R.δ_z_nonneg; have := R.M_z_nonneg
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by grind : 0 ≤ R.M_z + R.δ_z); grind
  have hsq := sgl_sqrt_sumSq_bounds hp2 hpM hg01 hg1p hsSqF hsSqNN hsSqLe heSnn hsjErr hLo hHi
  rcases hsq with ⟨_, hsNormNN, hUp, hDn⟩
  let sEx : Fin P.p → Rat := fun j =>
    ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
  let S_sq := rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (sEx j))
  have hNormEq : ∀ t : Rat, 0 < t →
      P.sglProxNormSq gF Lg β t = S_sq / ratSq (Lg + rho0 + P.gWeight gF / t) := by
    intro t ht
    have hdPos : 0 < Lg + rho0 + P.gWeight gF / t := by have := rat_div_pos hgwPos ht; grind
    have hdNe : Lg + rho0 + P.gWeight gF / t ≠ 0 := by grind
    have heq : S_sq / ratSq (Lg + rho0 + P.gWeight gF / t) =
        (1 / ratSq (Lg + rho0 + P.gWeight gF / t)) * S_sq := by grind
    rw [heq]; dsimp only [S_sq]; unfold UnifiedProb.sglProxNormSq rangeSum; rw [← finSum_mul_left]
    refine finSum_congr fun j => ?_
    by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
    · simp only [hr, and_self, ↓reduceIte]
      have ⟨hρ, hlo, hhi⟩ := hUnb j hr.1 hr.2
      unfold UnifiedProb.sglProxCoord; rw [hρ, hlo, hhi]; unfold optClamp; dsimp only [sEx]
      unfold ratSq; grind
    · simp only [hr, ↓reduceIte]; grind
  have hSnn : 0 ≤ S_sq := rangeSum_nonneg fun j _ _ => ratSq_nonneg _
  have hTopS : S_sq ≤ ratSq ((P.p : Rat) * R.M_z) := by
    have hzBd := (sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).1
    have h1 : S_sq ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq R.M_z := by
      dsimp only [S_sq]; rw [← P.rangeSum_const_eq_size gF]
      refine rangeSum_le fun j _ _ => rat_sq_le_sq_of_abs_le ?_
      rw [rat_abs_of_nn R.M_z_nonneg]
      exact Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j)) (hzBd j)
    have hszP2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ ratSq (P.p : Rat) := by
      have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
      have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
        Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)
      have := Rat.mul_le_mul_of_nonneg_left hp1 (Rat.natCast_nonneg (a := P.p)); unfold ratSq; grind
    have hm := Rat.mul_le_mul_of_nonneg_right hszP2 (ratSq_nonneg R.M_z)
    have heq : ratSq (P.p : Rat) * ratSq R.M_z = ratSq ((P.p : Rat) * R.M_z) := by
      unfold ratSq; grind
    grind
  obtain ⟨sLo, sHi, hsLo0, hsLoHi, hsHiTop, hsDiff, hsLoSq, hsHiSq⟩ :=
    sgl_ratSqrtBracket_exists hSnn (Rat.mul_nonneg Rat.natCast_nonneg R.M_z_nonneg) hTopS 1600
  have hsNormBig : pow2Z (-450) ≤ f64ValRat (f64Sqrt sSq) :=
    Rat.le_trans (pow2Z_le_of_le (show (-450 : Int) ≤ -50 by omega))
      (Rat.le_trans R.hNoOverflow.2.2.2.2.2.2.2.1
        (Rat.le_trans (R.hgwLo gF hkind hgwPos) (Rat.le_of_lt hGtR)))
  have hsLoLe := (hDn sLo hsLo0 hsLoSq).2 hsNormBig
  have hsNormLe : f64ValRat (f64Sqrt sSq) ≤
      (1 + 6 * (P.p : Rat) * u64) * (sHi + ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (R.δ_z + u64 * (R.M_z + R.δ_z))) := by
    by_cases hUbig : pow2Z (-450) ≤ sHi + ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (R.δ_z + u64 * (R.M_z + R.δ_z))
    · exact (hUp sHi (Rat.le_trans hsLo0 hsLoHi) hsHiSq).2 hUbig
    · exfalso
      have h1 := (hUp sHi (Rat.le_trans hsLo0 hsLoHi) hsHiSq).1
      have hpu4 : 4 * (P.p : Rat) * u64 ≤ 1 / 2 := by
        have hp20 := dim_le_pow2Z20_z hpM
        have ha := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos) hp20
          u64_le_pow2Z_z (c := -33) (by omega)
        have hb := pow2Z_le_of_le (show (-33 : Int) ≤ -(4 : Nat) by omega)
        rw [pow2Z_neg_eq'' 4 (by omega)] at hb; grind
      have h2 : (1 + 4 * (P.p : Rat) * u64) * (sHi + ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (R.δ_z + u64 * (R.M_z + R.δ_z))) ≤ 2 * pow2Z (-450) :=
        rat_mul_le_mul_nn
          (show 0 ≤ 1 + 4 * (P.p : Rat) * u64 by
            have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos); grind)
          (by have := Rat.le_trans hsLo0 hsLoHi
              have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)) heSnn; grind)
          (by grind) (by grind)
      have h520 : pow2Z (-520) ≤ pow2Z (-450) := pow2Z_le_of_le (by omega)
      have hgw50 : pow2Z (-50) ≤ f64ValRat (f64Sqrt sSq) :=
        Rat.le_trans R.hNoOverflow.2.2.2.2.2.2.2.1
          (Rat.le_trans (R.hgwLo gF hkind hgwPos) (Rat.le_of_lt hGtR))
      have h448 : 4 * pow2Z (-450) = pow2Z (-448) := by
        rw [show (-448 : Int) = -450 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
      have hlt := pow2Z_lt_of_lt_z (show (-448 : Int) < -50 by omega)
      have := pow2Z_pos (-450); grind
  have hbGeLo : (sLo - P.gWeight gF) / (Lg + rho0) ≤ bEx := by
    have hbPos : 0 < bEx := by grind
    have hden : 0 < Lg + rho0 + P.gWeight gF / bEx := by have := rat_div_pos hgwPos hbPos; grind
    have h1 := hNormEq bEx hbPos ▸ hbOk
    have h2 : ratSq (sLo / (Lg + rho0 + P.gWeight gF / bEx)) ≤ ratSq bEx := by
      have ha := rat_div_le_div_of_nonneg_right hsLoSq
        (show 0 < ratSq (Lg + rho0 + P.gWeight gF / bEx) from rat_mul_pos hden hden)
      have hne : Lg + rho0 + P.gWeight gF / bEx ≠ 0 := by grind
      rw [ratSq_div sLo (Lg + rho0 + P.gWeight gF / bEx) hne] at ha
      exact Rat.le_trans ha h1
    have h3 := rat_le_of_sq_le (rat_div_nonneg hsLo0 hden) (Rat.le_of_lt hbPos) h2
    rw [rat_div_le_iff hden] at h3
    have : bEx ≠ 0 := by grind
    have halg : bEx * (Lg + rho0 + P.gWeight gF / bEx) = bEx * (Lg + rho0) + P.gWeight gF := by
      grind
    rw [halg] at h3; rw [rat_div_le_iff hApos]; grind
  have haLeHi : aEx ≤ (sHi - P.gWeight gF) / (Lg + rho0) ∨ aEx = 0 := by
    by_cases haP : 0 < aEx
    · left
      have hden : 0 < Lg + rho0 + P.gWeight gF / aEx := by have := rat_div_pos hgwPos haP; grind
      have h1 := hNormEq aEx haP ▸ haOk haP
      have h2 : ratSq aEx ≤ ratSq (sHi / (Lg + rho0 + P.gWeight gF / aEx)) := by
        have ha := rat_div_le_div_of_nonneg_right hsHiSq
          (show 0 < ratSq (Lg + rho0 + P.gWeight gF / aEx) from rat_mul_pos hden hden)
        have hne : Lg + rho0 + P.gWeight gF / aEx ≠ 0 := by grind
        rw [ratSq_div sHi (Lg + rho0 + P.gWeight gF / aEx) hne] at ha
        exact Rat.le_trans (Rat.le_of_lt h1) ha
      have h3 := rat_le_of_sq_le ha0 (rat_div_nonneg (Rat.le_trans hsLo0 hsLoHi) hden) h2
      rw [rat_le_div_iff hden] at h3
      have : aEx ≠ 0 := by grind
      have halg : aEx * (Lg + rho0 + P.gWeight gF / aEx) = aEx * (Lg + rho0) + P.gWeight gF := by
        grind
      rw [halg] at h3; rw [rat_le_div_iff hApos]; grind
    · right; grind
  have hpow := tier2_pow2_bounds R
  have hsDiffLe : (sHi - sLo) / (Lg + rho0) ≤ eta64 := by
    rw [hsDiff, rat_div_le_iff hApos]
    have hp20 := dim_le_pow2Z20_z hpM
    have hMz402 := hpow.2.2.2.2.2.1
    have hρMinb := R.hNoOverflow.2.2.2.2.2.2.1
    have hpMz : (P.p : Rat) * R.M_z ≤ pow2Z 422 :=
      pow2Z_mul_le_z Rat.natCast_nonneg R.M_z_nonneg hp20 hMz402 (c := 422) (by omega)
    have hdiv1 := rat_div_le_div_of_nonneg_right hpMz (pow2Nat_pos 1600)
    have hdiv2 := pow2Z_div_pow2Nat_le 422 1600 (-1125) (by omega)
    have hηA : pow2Z (-1125) ≤ eta64 * (Lg + rho0) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hρMinb (by grind : R.ρMin ≤ Lg + rho0))
        (Rat.le_of_lt eta64_pos)
      have h2 : eta64 * pow2Z (-50) = pow2Z (-1125) := by unfold eta64; rw [← pow2Z_add]; rfl
      grind
    exact Rat.le_trans hdiv1 (Rat.le_trans hdiv2 hηA)
  have hsHiDiv : sHi / (Lg + rho0) ≤ R.T0_sgl := by
    have h1 := rat_div_le_div_of_nonneg_right hsHiTop hApos
    have hinv := rat_one_div_le_one_div R.hρMinPos (show R.ρMin ≤ Lg + rho0 by grind)
    have h2 := Rat.mul_le_mul_of_nonneg_left hinv
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.M_z_nonneg)
    have he : ∀ a b : Rat, a * (1 / b) = a / b := fun _ _ => by grind
    rw [he, he] at h2
    have h3 : (P.p : Rat) * R.M_z / R.ρMin = (P.p : Rat) * (R.M_z / R.ρMin) := by
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      grind
    have h4 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.hMβ
    unfold Tier2BlockRegime.T0_sgl; grind
  have hszEDiv : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0) ≤
      (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel := by
    have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
      Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)
    have hnum : R.δ_z + u64 * (R.M_z + R.δ_z) ≤
        R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64) := by
      have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 15) (Rat.le_of_lt u64_pos))
        (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z)
      have := Rat.mul_nonneg (Rat.le_of_lt (pow2Z_pos 400))
        (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
      grind
    have h1 := rat_div_le_div_of_nonneg_right
      (rat_mul_le_mul_nn Rat.natCast_nonneg heSnn hszLeP hnum) hApos
    have hinv := rat_one_div_le_one_div R.hρMinPos (show R.ρMin ≤ Lg + rho0 by grind)
    have hXnn : 0 ≤ R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64) :=
      Rat.le_trans heSnn hnum
    have h2 := Rat.mul_le_mul_of_nonneg_left hinv
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hXnn)
    have he : ∀ a b : Rat, a * (1 / b) = a / b := fun _ _ => by grind
    rw [he, he] at h2
    have hwMinLeMw : R.wMin ≤ R.M_w := Rat.le_trans (R.hgwLo gF hkind hgwPos) (R.hgwHi gF)
    have h1w : 1 ≤ R.M_w / R.wMin := by
      have h := rat_div_le_div_of_nonneg_right hwMinLeMw R.hwMinPos
      have : R.wMin ≠ 0 := by have := R.hwMinPos; grind
      rwa [show R.wMin / R.wMin = 1 by grind] at h
    have h3 := Rat.mul_le_mul_of_nonneg_left h1w
      (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hXnn) R.hρMinPos)
    have htail : 0 ≤ (1 / 4) * (R.M_w / R.ρMin) * (16 * (P.p : Rat) * u64) :=
      Rat.mul_nonneg
        (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 / 4) (rat_div_nonneg R.hMw R.hρMinPos))
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.le_of_lt u64_pos))
    have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
    have : R.wMin ≠ 0 := by have := R.hwMinPos; grind
    unfold Tier2BlockRegime.γ_sgl_rel; grind
  have hpu6 : 6 * (P.p : Rat) * u64 ≤ 1 / 4 := by
    have hp20 := dim_le_pow2Z20_z hpM
    have ha := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos) hp20
      u64_le_pow2Z_z (c := -33) (by omega)
    have hb := pow2Z_le_of_le (show (-33 : Int) ≤ -(5 : Nat) by omega)
    rw [pow2Z_neg_eq'' 5 (by omega)] at hb; grind
  have h6puLeγ : 6 * (P.p : Rat) * u64 ≤ (1 / 2) * R.γ_sgl_rel := by
    unfold Tier2BlockRegime.γ_sgl_rel
    have h1 : 0 ≤ (4 * (P.p : Rat) *
        (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin := by
      have := R.δ_z_nonneg; have := R.M_z_nonneg
      have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16)
        (Rat.le_of_lt u64_pos)) (by grind : 0 ≤ R.M_z + R.δ_z)
      have := Rat.mul_nonneg (Rat.le_of_lt (pow2Z_pos 400))
        (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
      exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
        (by grind)) R.hwMinPos
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos); grind
  have hUpDiv := rat_div_le_div_of_nonneg_right hsNormLe hApos
  have hDnDiv := rat_div_le_div_of_nonneg_right hsLoLe hApos
  have h1 : f64ValRat (f64Sqrt sSq) / (Lg + rho0) ≤ (1 + 6 * (P.p : Rat) * u64) *
      (sHi / (Lg + rho0) + ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0)) := by
    have : Lg + rho0 ≠ 0 := by grind
    grind
  have h2 : sLo / (Lg + rho0) ≤
      (1 + 6 * (P.p : Rat) * u64) * (f64ValRat (f64Sqrt sSq) / (Lg + rho0)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0) := by
    have : Lg + rho0 ≠ 0 := by grind
    grind
  have h3 : (6 * (P.p : Rat) * u64) * (sHi / (Lg + rho0)) ≤ (1 / 2) * R.T0_sgl * R.γ_sgl_rel := by
    have ha := Rat.mul_le_mul_of_nonneg_left hsHiDiv
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) (Rat.natCast_nonneg (a := P.p)))
        (Rat.le_of_lt u64_pos))
    have hb := Rat.mul_le_mul_of_nonneg_right h6puLeγ (Rat.le_of_lt R.T0_sgl_pos); grind
  have h4 : (6 * (P.p : Rat) * u64) * (((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0)) ≤
      (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel := by
    have ha := rat_mul_le_mul_nn
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) (Rat.natCast_nonneg (a := P.p)))
        (Rat.le_of_lt u64_pos))
      (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)) heSnn) hApos)
      (by grind : 6 * (P.p : Rat) * u64 ≤ 1) hszEDiv
    grind
  have h5 : (6 * (P.p : Rat) * u64) * (f64ValRat (f64Sqrt sSq) / (Lg + rho0)) ≤
      ((3 / 4) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel := by
    have hsnBd : f64ValRat (f64Sqrt sSq) / (Lg + rho0) ≤
        (5 / 4) * (R.T0_sgl + (1 / 4) * (R.M_w / R.ρMin)) := by
      have ha : (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel ≤ (1 / 4) * (R.M_w / R.ρMin) := by
        have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hγLt1)
          (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 / 4) (rat_div_nonneg R.hMw R.hρMinPos)); grind
      have hb := rat_mul_le_mul_nn
        (show 0 ≤ 1 + 6 * (P.p : Rat) * u64 by
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos); grind)
        (show 0 ≤ sHi / (Lg + rho0) + ((P.g1 gF - P.g0 gF : Nat) : Rat) *
            (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0) by
          have hA1 := rat_div_nonneg (Rat.le_trans hsLo0 hsLoHi) hApos
          have hA2 := rat_div_nonneg
            (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)) heSnn) hApos
          grind)
        (by grind : 1 + 6 * (P.p : Rat) * u64 ≤ 5 / 4)
        (by grind : sHi / (Lg + rho0) + ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0) ≤ R.T0_sgl + (1 / 4) * (R.M_w / R.ρMin))
      grind
    have hc := rat_mul_le_mul_nn
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) (Rat.natCast_nonneg (a := P.p)))
        (Rat.le_of_lt u64_pos))
      (rat_div_nonneg hsNormNN hApos) h6puLeγ hsnBd
    have hd : 0 ≤ R.T0_sgl * R.γ_sgl_rel :=
      Rat.mul_nonneg (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
    have he : 0 ≤ (R.M_w / R.ρMin) * R.γ_sgl_rel :=
      Rat.mul_nonneg (rat_div_nonneg R.hMw R.hρMinPos) R.γ_sgl_rel_nonneg
    grind
  have h100nn : 0 ≤ R.T0_sgl / pow2Nat 100 :=
    rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)
  have hT0γNN : 0 ≤ R.T0_sgl * R.γ_sgl_rel :=
    Rat.mul_nonneg (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
  have hMwγNN : 0 ≤ (R.M_w / R.ρMin) * R.γ_sgl_rel :=
    Rat.mul_nonneg (rat_div_nonneg R.hMw R.hρMinPos) R.γ_sgl_rel_nonneg
  have hAne : Lg + rho0 ≠ 0 := by grind
  have hsplitT : (f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0) =
      f64ValRat (f64Sqrt sSq) / (Lg + rho0) - P.gWeight gF / (Lg + rho0) := by grind
  have hsplitLo : (sLo - P.gWeight gF) / (Lg + rho0) =
      sLo / (Lg + rho0) - P.gWeight gF / (Lg + rho0) := by grind
  have hsplitHi : (sHi - P.gWeight gF) / (Lg + rho0) =
      sHi / (Lg + rho0) - P.gWeight gF / (Lg + rho0) := by grind
  have hsplitDiff : (sHi - sLo) / (Lg + rho0) = sHi / (Lg + rho0) - sLo / (Lg + rho0) := by grind
  have htFlPos : 0 < (f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0) :=
    rat_div_pos (by grind) hApos
  rw [rat_abs_le_iff]; constructor
  · rcases haLeHi with haLe | haZ <;> (have := eta64_pos; grind)
  · have := eta64_pos; grind

/-- Closed-form `uniform_unb` accuracy (`|scale * sj - P.sglProxCoord gF Lg β j bEx| ≤ R.ε_sgl`). -/
public theorem sgl_unb_coord_err_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    {LgW gwW rho0W sSq : BitVec 64} {Lg rho0 aEx bEx : Rat}
    (hLgF : f64IsFinite LgW = true) (hLgV : f64ValRat LgW = Lg)
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (hrho0F : f64IsFinite rho0W = true) (hrho0V : f64ValRat rho0W = rho0)
    (hUnb : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      P.rho j = rho0 ∧ P.lo j = none ∧ P.hi j = none)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (hbOk : P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    {sjVec : Fin P.p → BitVec 64}
    (hsSqF : f64IsFinite sSq = true) (hsSqNN : 0 ≤ f64ValRat sSq)
    (hsSqLe : f64ValRat sSq ≤ pow2Z 1020)
    (hsjFin : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → f64IsFinite (sjVec j) = true)
    (hsjAbs : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (sjVec j)).abs ≤ (1 + u64) * (R.M_z + R.δ_z))
    (hsjErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (sjVec j) - ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤
        R.δ_z + u64 * (R.M_z + R.δ_z))
    (hLo : ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat sSq)
    (hHi : f64ValRat sSq ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64)) :
    let sNorm := f64Sqrt sSq
    let scale := if fcmpLeaf .gt .d sNorm gwW then
      f64Div (f64Sub 0x3FF0000000000000#64 (f64Div gwW sNorm)) (f64Add LgW rho0W) else 0#64
    f64IsFinite sNorm = true ∧
    (fcmpLeaf .gt .d sNorm gwW = true →
      (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d sNorm)).isNaN = false ∧
      (UnpackedFloat.sub .binary64 (unpackFloat .d 0x3FF0000000000000#64)
        (unpackFloat .d (f64Div gwW sNorm))).isNaN = false ∧
      (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rho0W)).isNaN = false ∧
      (UnpackedFloat.div .binary64
        (unpackFloat .d (f64Sub 0x3FF0000000000000#64 (f64Div gwW sNorm)))
        (unpackFloat .d (f64Add LgW rho0W))).isNaN = false) ∧
    f64IsFinite scale = true ∧
    ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      let nb := f64Mul scale (sjVec j)
      (UnpackedFloat.mul .binary64
        (unpackFloat .d scale) (unpackFloat .d (sjVec j))).isNaN = false ∧
      f64IsFinite nb = true ∧
      (loSat (P.lo j) (f64ValRat nb) ∧ hiSat (P.hi j) (f64ValRat nb)) ∧
      (f64ValRat nb - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl := by
  intro sNorm scale
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hp2 : 2 ≤ P.p := by omega
  have hg0Lt : P.g0 gF < P.p := Nat.lt_of_lt_of_le (P.hgPtrMono gF) hg1p
  have hρ0Eq : P.rho ⟨P.g0 gF, hg0Lt⟩ = rho0 :=
    (hUnb ⟨P.g0 gF, hg0Lt⟩ (Nat.le_refl _) (P.hgPtrMono gF)).1
  have hρ0Lo : R.ρMin ≤ rho0 := hρ0Eq ▸ R.hrhoLo ⟨P.g0 gF, hg0Lt⟩
  have hρ0Hi : rho0 ≤ R.M_ρ := hρ0Eq ▸ R.hrhoHi ⟨P.g0 gF, hg0Lt⟩
  have hApos : 0 < Lg + rho0 := by have := R.hρMinPos; grind
  have ⟨hsNormF, _⟩ := fsqrt_finite_of_nonneg hsSqF hsSqNN
  have hsNormFin : f64IsFinite sNorm = true := (fsqrt_finite_of_nonneg hsSqF hsSqNN).2
  by_cases hGt : fcmpLeaf .gt .d sNorm gwW = true
  · have hGtR : P.gWeight gF < f64ValRat sNorm := by
      have := (fcmpLeaf_eq_rat_gt hsNormFin hgwF).mp hGt; rwa [hgwV] at this
    have hsc := sgl_unb_scale_pure R gF hgwPos hLgF hLgV hLgNN hLgLe hgwF hgwV hrho0F hrho0V
      hρ0Lo hρ0Hi hsNormFin hGtR
    rcases hsc with ⟨hqNN, hnumNN, hdenNN, hscNN, hscF0, hscErr, hscAbs⟩
    have hscEq : scale =
        f64Div (f64Sub 0x3FF0000000000000#64 (f64Div gwW sNorm)) (f64Add LgW rho0W) := by
      dsimp only [scale]; simp only [hGt, ↓reduceIte]
    have hscF : f64IsFinite scale = true := hscEq.symm ▸ hscF0
    rw [← hscEq] at hscErr hscAbs
    let scEx := (1 - P.gWeight gF / f64ValRat sNorm) / (Lg + rho0)
    have hscExNN : 0 ≤ scEx := rat_div_nonneg (by
      have h1 : P.gWeight gF / f64ValRat sNorm ≤ 1 := by
        rw [rat_div_le_iff (by grind : 0 < f64ValRat sNorm)]; grind
      grind) hApos
    have hscExLe : scEx ≤ 1 / (Lg + rho0) := rat_div_le_div_of_nonneg_right
      (by have := rat_div_nonneg (Rat.le_of_lt hgwPos) (by grind : 0 < f64ValRat sNorm); grind)
      hApos
    refine ⟨hsNormFin, fun _ => ⟨hqNN, hnumNN, hdenNN, hscNN⟩, hscF, fun j hj0 hj1 => ?_⟩
    have ⟨hρj, hloj, hhij⟩ := hUnb j hj0 hj1
    have hsjF := hsjFin j hj0 hj1
    have hsjA := hsjAbs j hj0 hj1
    have hsjE := hsjErr j hj0 hj1
    let sExJ := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
    have ⟨hnbNN, hnbNO⟩ := fmul_nearestOrOverflow hscF hsjF
    have hpow := tier2_pow2_bounds R
    have h403 : R.M_z + R.δ_z ≤ pow2Z 403 :=
      pow2Z_sum_le_z hpow.2.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (k := 402) (c := 403) (by omega) (by omega) (by omega)
    have hMzdzNN : 0 ≤ R.M_z + R.δ_z := by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind
    have hnbProdAbs : (f64ValRat scale * f64ValRat (sjVec j)).abs ≤
        (1 + 10 * u64) * (R.M_z + R.δ_z) / (Lg + rho0) := by
      rw [rat_abs_mul]
      have h1 := rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hscAbs hsjA
      have h8u : 8 * u64 ≤ 1 := by
        unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(3 : Nat) by omega)
        rw [pow2Z_neg_eq'' 3 (by omega)] at h; grind
      have hprod : (1 + 8 * u64) * (1 + u64) ≤ 1 + 10 * u64 := by
        have := Rat.mul_le_mul_of_nonneg_right h8u (Rat.le_of_lt u64_pos); grind
      have h2 := Rat.mul_le_mul_of_nonneg_right hprod (rat_div_nonneg hMzdzNN hApos)
      have : Lg + rho0 ≠ 0 := by grind
      grind
    have hnbF : f64IsFinite (f64Mul scale (sjVec j)) = true := by
      refine f64IsFinite_of_nearestOrOverflow_lt hnbNO ?_
      have hρ50 := R.hNoOverflow.2.2.2.2.2.2.1
      have h10u : 1 + 10 * u64 ≤ 2 := by
        unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(4 : Nat) by omega)
        rw [pow2Z_neg_eq'' 4 (by omega)] at h; grind
      have hnum : (1 + 10 * u64) * (R.M_z + R.δ_z) ≤ pow2Z 404 := by
        have h1 := rat_mul_le_mul_nn (by have := u64_pos; grind) hMzdzNN h10u h403
        have h404 : 2 * pow2Z 403 = pow2Z 404 := by rw [← pow2Z_add_one]; rfl
        grind
      have hdiv : (1 + 10 * u64) * (R.M_z + R.δ_z) / (Lg + rho0) ≤ pow2Z 454 := by
        rw [rat_div_le_iff hApos]
        have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hρ50 (by grind : R.ρMin ≤ Lg + rho0))
          (Rat.le_of_lt (pow2Z_pos 454))
        rw [← pow2Z_add] at h1; exact Rat.le_trans hnum h1
      exact pow2Z_le_lt_maxFinP_z (Rat.le_trans hnbProdAbs hdiv) (by omega)
    have hnbMix := fmul_mixedRnErr hscF hsjF hnbF
    unfold MixedRnErr at hnbMix
    have hnbFpErr : (f64ValRat (f64Mul scale (sjVec j)) - scEx * sExJ).abs ≤
        (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-500) := by
      have ht1 := rat_abs_add_le
        (f64ValRat (f64Mul scale (sjVec j)) - f64ValRat scale * f64ValRat (sjVec j))
        (f64ValRat scale * f64ValRat (sjVec j) - scEx * sExJ)
      rw [show f64ValRat (f64Mul scale (sjVec j)) - f64ValRat scale * f64ValRat (sjVec j) +
            (f64ValRat scale * f64ValRat (sjVec j) - scEx * sExJ) =
          f64ValRat (f64Mul scale (sjVec j)) - scEx * sExJ by grind] at ht1
      have ht2 := rat_abs_add_le ((f64ValRat scale - scEx) * f64ValRat (sjVec j))
        (scEx * (f64ValRat (sjVec j) - sExJ))
      rw [show (f64ValRat scale - scEx) * f64ValRat (sjVec j) +
            scEx * (f64ValRat (sjVec j) - sExJ) =
          f64ValRat scale * f64ValRat (sjVec j) - scEx * sExJ by grind,
        rat_abs_mul, rat_abs_mul, rat_abs_of_nn hscExNN] at ht2
      have hterm1 := rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hscErr hsjA
      have hterm2 := rat_mul_le_mul_nn hscExNN (rat_abs_nonneg _) hscExLe hsjE
      have hterm3 := Rat.mul_le_mul_of_nonneg_left hnbProdAbs (Rat.le_of_lt u64_pos)
      have hinvρ := rat_one_div_le_one_div R.hρMinPos (show R.ρMin ≤ Lg + rho0 by grind)
      have h10u : 7 * (1 + u64) + 1 + (1 + 10 * u64) ≤ 12 := by
        unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(4 : Nat) by omega)
        rw [pow2Z_neg_eq'' 4 (by omega)] at h; grind
      have hcoef := Rat.mul_le_mul_of_nonneg_right h10u
        (rat_div_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMzdzNN) hApos)
      have hmainA : (7 * u64 / (Lg + rho0)) * ((1 + u64) * (R.M_z + R.δ_z)) +
            (1 / (Lg + rho0)) * (R.δ_z + u64 * (R.M_z + R.δ_z)) +
            u64 * ((1 + 10 * u64) * (R.M_z + R.δ_z) / (Lg + rho0)) ≤
          (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / (Lg + rho0) := by
        have : Lg + rho0 ≠ 0 := by grind
        grind
      have hmainρ : (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / (Lg + rho0) ≤
          (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin := by
        have hm := Rat.mul_le_mul_of_nonneg_left hinvρ
          (show 0 ≤ R.δ_z + 12 * u64 * (R.M_z + R.δ_z) by
            have := R.δ_z_nonneg
            have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 12)
              (Rat.le_of_lt u64_pos)) hMzdzNN; grind)
        have he : ∀ a b : Rat, a * (1 / b) = a / b := fun _ _ => by grind
        rwa [he, he] at hm
      have hetaBd : eta64 * ((1 + u64) * (R.M_z + R.δ_z)) + eta64 ≤ pow2Z (-500) := by
        have h1 : (1 + u64) * (R.M_z + R.δ_z) ≤ pow2Z 404 := by
          have ha := rat_mul_le_mul_nn (by have := u64_pos; grind) hMzdzNN
            (by have := u64_le_half_z; grind : 1 + u64 ≤ 2) h403
          have h404 : 2 * pow2Z 403 = pow2Z 404 := by rw [← pow2Z_add_one]; rfl
          grind
        have h2 := pow2Z_mul_le_z (Rat.le_of_lt eta64_pos)
          (Rat.mul_nonneg (by have := u64_pos; grind) hMzdzNN) eta64_le_pow2Z_z h1
          (c := -671) (by omega)
        have h3 := pow2Z_sum_le_z h2 eta64_le_pow2Z_z (k := -671) (c := -670)
          (by omega) (by omega) (by omega)
        exact Rat.le_trans h3 (pow2Z_le_of_le (by omega))
      have heqE : (7 * u64 / (Lg + rho0) + eta64) * ((1 + u64) * (R.M_z + R.δ_z)) =
          (7 * u64 / (Lg + rho0)) * ((1 + u64) * (R.M_z + R.δ_z)) +
          eta64 * ((1 + u64) * (R.M_z + R.δ_z)) := by grind
      grind
    refine ⟨hnbNN, hnbF, by rw [hloj, hhij]; exact ⟨trivial, trivial⟩, ?_⟩
    have h500 : pow2Z (-500) ≤ pow2Z (-330) := pow2Z_le_of_le (by omega)
    have h12le16 : (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤
        (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin :=
      rat_div_le_div_of_nonneg_right
        (by have := Rat.mul_nonneg
              (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
              hMzdzNN; grind) R.hρMinPos
    have hsExLe : sExJ.abs ≤ R.M_z :=
      Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j))
        ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).1 j)
    by_cases hγBig : 1 ≤ R.γ_sgl_rel
    · have hscExS : (scEx * sExJ).abs ≤ R.M_z / R.ρMin := by
        rw [rat_abs_mul, rat_abs_of_nn hscExNN]
        have h1 := rat_mul_le_mul_nn hscExNN (rat_abs_nonneg _) hscExLe hsExLe
        have h2 := rat_one_div_le_one_div R.hρMinPos (show R.ρMin ≤ Lg + rho0 by grind)
        have h3 := Rat.mul_le_mul_of_nonneg_right h2 R.M_z_nonneg
        have he : ∀ a b : Rat, (1 / b) * a = a / b := fun _ _ => by grind
        rw [he, he] at h3; grind
      have hwLe : (P.sglProxCoord gF Lg β j bEx).abs ≤ R.M_z / R.ρMin + R.M_β :=
        Rat.le_trans (P.sglProxCoord_abs_le_inf gF
            (fun c => by have := R.hrhoLo c; have := R.hρMinPos; grind)
          (by grind : 0 < bEx) β j) ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).2.1 j)
      have h2T0 : 2 * (R.M_z / R.ρMin + R.M_β) ≤ R.T0_sgl := by
        have hpGe2 : (2 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hp2
        have h1 := Rat.mul_le_mul_of_nonneg_right hpGe2
          (show 0 ≤ R.M_z / R.ρMin + R.M_β by
            have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind)
        unfold Tier2BlockRegime.T0_sgl; grind
      have hT0γ : R.T0_sgl ≤ R.T0_sgl * R.γ_sgl_rel := by
        have := Rat.mul_le_mul_of_nonneg_left hγBig (Rat.le_of_lt R.T0_sgl_pos); grind
      have htri := rat_abs_add_le (f64ValRat (f64Mul scale (sjVec j)) - scEx * sExJ)
        (scEx * sExJ - P.sglProxCoord gF Lg β j bEx)
      rw [show f64ValRat (f64Mul scale (sjVec j)) - scEx * sExJ +
            (scEx * sExJ - P.sglProxCoord gF Lg β j bEx) =
          f64ValRat (f64Mul scale (sjVec j)) - P.sglProxCoord gF Lg β j bEx by grind] at htri
      have htri2 := rat_abs_add_le (scEx * sExJ) (-P.sglProxCoord gF Lg β j bEx)
      rw [show scEx * sExJ + -P.sglProxCoord gF Lg β j bEx =
            scEx * sExJ - P.sglProxCoord gF Lg β j bEx by grind, rat_abs_neg] at htri2
      have hrestNN : 0 ≤ R.ε_elit + (R.M_z / R.wMin) *
          ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) := by
        have := R.ε_elit_nonneg
        have h1 := Rat.mul_nonneg
          (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) (Rat.le_of_lt u64_pos))
          (Rat.le_of_lt R.T0_sgl_pos)
        have h2 := rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)
        have h3 := Rat.mul_nonneg (show 0 ≤ R.T0_sgl + R.M_w / R.ρMin by
          have := R.T0_sgl_pos; have := rat_div_nonneg R.hMw R.hρMinPos; grind) R.γ_sgl_rel_nonneg
        have := eta64_pos
        have := Rat.mul_nonneg (rat_div_nonneg R.M_z_nonneg R.hwMinPos) (by grind :
          0 ≤ (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel)
        grind
      have := R.hMβ; unfold Tier2BlockRegime.ε_sgl; grind
    · have hγLt1 : R.γ_sgl_rel < 1 := by grind
      let tFl := (f64ValRat sNorm - P.gWeight gF) / (Lg + rho0)
      have htFlPos : 0 < tFl := rat_div_pos (by grind) hApos
      have hscProxEq : scEx * sExJ = P.sglProxCoord gF Lg β j tFl := by
        unfold UnifiedProb.sglProxCoord; rw [hρj, hloj, hhij]; unfold optClamp
        dsimp only [scEx, tFl, sExJ]
        have : Lg + rho0 ≠ 0 := by grind
        have : f64ValRat sNorm - P.gWeight gF ≠ 0 := by grind
        have : f64ValRat sNorm ≠ 0 := by grind
        have : Lg + rho0 + P.gWeight gF / ((f64ValRat sNorm - P.gWeight gF) / (Lg + rho0)) =
            (Lg + rho0) * f64ValRat sNorm / (f64ValRat sNorm - P.gWeight gF) := by grind
        rw [this]; grind
      have hLip := P.sglProxCoord_lipschitz gF hLgNN hgwPos (by grind : 0 < bEx) htFlPos β j
      rw [← hscProxEq] at hLip
      have htFlDiff := sgl_unb_tFl_diff_pure R gF hkind hgwPos hsz2 hLgNN hLgLe hρ0Lo hUnb
        hBox hβBd ha0 hab hdiff hbOk haOk hsSqF hsSqNN hsSqLe hsjErr hLo hHi hGtR hγLt1
      have hLipBd : (scEx * sExJ - P.sglProxCoord gF Lg β j bEx).abs ≤
          (R.M_z / R.wMin) * ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) := by
        have h1 : sExJ.abs / P.gWeight gF ≤ R.M_z / R.wMin := by
          have ha := rat_div_le_div_of_nonneg_right hsExLe hgwPos
          have hb := rat_one_div_le_one_div R.hwMinPos (R.hgwLo gF hkind hgwPos)
          have hc := Rat.mul_le_mul_of_nonneg_left hb R.M_z_nonneg
          have he : ∀ a b : Rat, a * (1 / b) = a / b := fun _ _ => by grind
          rw [he, he] at hc; exact Rat.le_trans ha hc
        have h2 := rat_mul_le_mul_nn (rat_div_nonneg (rat_abs_nonneg _) hgwPos) (rat_abs_nonneg _)
          h1 htFlDiff
        have h3 : eta64 + R.T0_sgl / pow2Nat 100 + (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel ≤
            (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
          have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) (Rat.le_of_lt u64_pos))
            (Rat.le_of_lt R.T0_sgl_pos)
          have := eta64_pos; grind
        have h4 := Rat.mul_le_mul_of_nonneg_left h3 (rat_div_nonneg R.M_z_nonneg R.hwMinPos)
        dsimp only [sExJ, tFl] at hLip h1 h2 ⊢; grind
      have htri := rat_abs_add_le (f64ValRat (f64Mul scale (sjVec j)) - scEx * sExJ)
        (scEx * sExJ - P.sglProxCoord gF Lg β j bEx)
      rw [show f64ValRat (f64Mul scale (sjVec j)) - scEx * sExJ +
            (scEx * sExJ - P.sglProxCoord gF Lg β j bEx) =
          f64ValRat (f64Mul scale (sjVec j)) - P.sglProxCoord gF Lg β j bEx by grind] at htri
      have hrestNN : 0 ≤ R.ε_elit + R.T0_sgl * R.γ_sgl_rel := by
        have := R.ε_elit_nonneg
        have := Rat.mul_nonneg (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
        grind
      unfold Tier2BlockRegime.ε_sgl; grind
  · have hsLeGw : f64ValRat sNorm ≤ P.gWeight gF := by
      by_cases hlt : P.gWeight gF < f64ValRat sNorm
      · exact absurd ((fcmpLeaf_eq_rat_gt hsNormFin hgwF).mpr (by rw [hgwV]; exact hlt)) hGt
      · grind
    have hsc0 : scale = 0#64 := by dsimp only [scale]; simp [hGt]
    refine ⟨hsNormFin, fun h => absurd h hGt, hsc0 ▸ f64IsFinite_zero, fun j hj0 hj1 => ?_⟩
    have ⟨_, hloj, hhij⟩ := hUnb j hj0 hj1
    have hsjF := hsjFin j hj0 hj1
    rw [hsc0]
    have ⟨hnbNN, hnbNO⟩ := fmul_nearestOrOverflow f64IsFinite_zero hsjF
    have hnbF : f64IsFinite (f64Mul 0#64 (sjVec j)) = true := by
      refine f64IsFinite_of_nearestOrOverflow_lt hnbNO ?_
      rw [f64ValRat_zero, show (0 : Rat) * f64ValRat (sjVec j) = 0 by grind,
        rat_abs_of_nn (a := (0 : Rat)) (by decide)]
      exact pow2Z_le_lt_maxFinP_z (Rat.le_of_lt (pow2Z_pos 0)) (by omega)
    have hnb0 : f64ValRat (f64Mul 0#64 (sjVec j)) = 0 := by
      have hnear := fmul_isNearestF64 f64IsFinite_zero hsjF hnbF
      rw [f64ValRat_zero, show (0 : Rat) * f64ValRat (sjVec j) = 0 by grind] at hnear
      have hle := hnear.2 0#64 f64IsFinite_zero
      rw [f64ValRat_zero, show (0 : Rat) - 0 = 0 by grind,
        rat_abs_of_nn (a := (0 : Rat)) (by decide)] at hle
      have hnn := rat_abs_nonneg (f64ValRat (f64Mul 0#64 (sjVec j)) - 0)
      have hze : (f64ValRat (f64Mul 0#64 (sjVec j)) - 0).abs = 0 := by grind
      rw [rat_abs_eq] at hze; split at hze <;> grind
    refine ⟨hnbNN, hnbF, by rw [hloj, hhij]; exact ⟨trivial, trivial⟩, ?_⟩
    rw [hnb0]
    exact (sgl_zeroBox_coord_err_pure R gF hkind hgwPos hsz2 hLgNN hLgLe hBox hβBd
      (fun k hk0 hk1 => by
        have ⟨_, hl, hh⟩ := hUnb k hk0 hk1; rw [hl, hh]; exact ⟨trivial, trivial⟩)
      ha0 hab hdiff haOk hsSqF hsSqNN hsSqLe hsjErr hLo hHi hsLeGw j hj0 hj1).2

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBranchMath
