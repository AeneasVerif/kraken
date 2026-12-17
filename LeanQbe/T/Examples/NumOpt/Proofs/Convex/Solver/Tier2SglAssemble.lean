/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglMath
import LeanQbe.T.FlatLemmas
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Proofs.Solver.Tier2SglAssemble`: Singleton, Zero-`X_g`, & Main-Path SGL Assembly

Pure zero-FrameCalc assembly lemmas (`<= std3`) converting coordinatewise SGL accuracy bounds
into the unified `Tier2GroupStepOk` contract:
1. `sgl_singleton_step_pure`: fast path `g1 - g0 = 1` (`0 < gw`).
2. `sgl_zeroX_assemble_pure`: `Lg = 0` (`X_g = 0`) path (`nb_j = optClamp(0)`).
3. `sgl_main_assemble_pure`: general `0 < Lg ≤ R.L_max` path with opaque rational bisection
   bracket `(aEx, bEx)`, proving `|nb_j| ≤ R.M_β` BEFORE Loop 2 and delivering `Tier2GroupStepOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglAssemble

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
open Float.Model

/-! ## 0. Private Pure-Kernel `Rat` Micro-Kit & Shared SGL Assembly Helpers -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_ne_gt {a b : Rat} (h : b < a) : a ≠ b := Rat.ne_of_gt h
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
private theorem r_u_nn : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_add_le_of_le_sub {a b c : Rat} (h : c ≤ a - b) : b + c ≤ a := by
  have h1 := r_ar (c := b) h; rwa [Rat.sub_add_cancel, Rat.add_comm] at h1
private theorem r_le_sub_of_add_le {a b c : Rat} (h : a + b ≤ c) : b ≤ c - a := by
  have h1 := r_ar (c := -a) h
  rwa [Rat.add_comm a b, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
    ← Rat.sub_eq_add_neg] at h1
private theorem r_le_add_of_sub_ge_neg {a b c d : Rat} (h : c - d ≤ a - b) (hc : 0 ≤ c) :
    b ≤ a + d := by
  have h0 : 0 - d ≤ a - b := r_tr (r_sub_le hc Rat.le_refl) h
  have h1 := r_ar (c := b + d) h0
  rw [Rat.sub_eq_add_neg, Rat.zero_add,
    show -d + (b + d) = (-d + d) + b by ac_rfl, Rat.neg_add_cancel, Rat.zero_add,
    Rat.sub_eq_add_neg, show a + -b + (b + d) = (-b + b) + (a + d) by ac_rfl,
    Rat.neg_add_cancel, Rat.zero_add] at h1
  exact h1
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_sub_add (a b c : Rat) : (a - b) + (b - c) = a - c := by
  simp only [Rat.sub_eq_add_neg]
  rw [show a + -b + (b + -c) = (-b + b) + (a + -c) by ac_rfl, Rat.neg_add_cancel, Rat.zero_add]
private theorem r_add_sub_add_r (a b c : Rat) : (a + c) - (b + c) = a - b := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [show a + c + (-b + -c) = (c + -c) + (a + -b) by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
private theorem r_sub_sub_cancel_r (a b c : Rat) : (a - c) - (b - c) = a - b := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show a + -c + (-b + c) = (c + -c) + (a + -b) by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
private theorem r_sub_add_sub_comm (a b c d : Rat) : (a - d) + (b - c) = (a + b) - (c + d) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_sub_mul_one (a x : Rat) : x - a * x = (1 - a) * x := by
  rw [r_sub_mul, Rat.one_mul]
private theorem r_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_two_mul (x : Rat) : 2 * x = x + x := by
  rw [show (2 : Rat) = 1 + 1 from Rat.natCast_add 1 1, Rat.add_mul, Rat.one_mul]
private theorem r_half_add_half : (1 / 2 : Rat) + 1 / 2 = 1 := by
  rw [← r_two_mul, Rat.mul_comm, r_div_mul_cancel (by decide : (2 : Rat) ≠ 0)]
private theorem r_one_sub_u64_ge_half : (1 / 2 : Rat) ≤ 1 - u64 := by
  have h1 := r_sub_le (Rat.le_refl (a := (1 : Rat))) u64_le_half_z
  have h2 : (1 : Rat) - 1 / 2 = 1 / 2 := by
    have h := r_add_sub_cancel (1 / 2 : Rat) (1 / 2); rwa [r_half_add_half] at h
  rwa [h2] at h1
private theorem r_one_sub_u64_pos : (0 : Rat) < 1 - u64 :=
  r_lt_le (rat_div_pos (by decide) (by decide)) r_one_sub_u64_ge_half
private theorem r_one_sub_u64_nn : (0 : Rat) ≤ 1 - u64 := Rat.le_of_lt r_one_sub_u64_pos
private theorem r_one_add_u64_nn : (0 : Rat) ≤ 1 + u64 := r_an (by decide) r_u_nn
private theorem r_one_le_one_add_u64 : (1 : Rat) ≤ 1 + u64 := r_le_add_r r_u_nn
private theorem r_one_add_u64_le_two : (1 : Rat) + u64 ≤ 2 := by
  have hu1 : u64 ≤ 1 := by
    unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
  rw [show (2 : Rat) = 1 + 1 from Rat.natCast_add 1 1]; exact r_al hu1
private theorem r_sq_zero : ratSq (0 : Rat) = 0 := by unfold ratSq; exact Rat.mul_zero 0
private theorem r_sq_sub_comm (a b : Rat) : ratSq (a - b) = ratSq (b - a) := by
  rw [← r_neg_sub a b]; unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
private theorem r_sq_sub (a b : Rat) : ratSq (a - b) = ratSq a - 2 * a * b + ratSq b := by
  unfold ratSq; rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show a * a + -(a * b) + (-(a * b) + b * b) = a * a + (-(a * b) + -(a * b)) + b * b by ac_rfl,
    ← Rat.neg_add, ← r_two_mul (a * b), ← Rat.mul_assoc]
private theorem r_abs_zero : (0 : Rat).abs = 0 := rat_abs_of_nn (by decide)
private theorem r_abs_tri {a b c : Rat} : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have h := rat_abs_add_le (a - b) (b - c); rwa [r_sub_add] at h
private theorem r_abs_le_of_diff {a b : Rat} : a.abs ≤ (a - b).abs + b.abs := by
  have h := rat_abs_add_le (a - b) b; rwa [Rat.sub_add_cancel] at h
private theorem r_le_of_abs_le {a b d : Rat} (h : (a - b).abs ≤ d) : a ≤ b + d := by
  have h1 := r_ar (c := b) (rat_abs_le_iff.mp h).2; rwa [Rat.sub_add_cancel, Rat.add_comm] at h1
private theorem r_ge_of_abs_le {a b d : Rat} (h : (a - b).abs ≤ d) : b - d ≤ a := by
  have h1 := r_ar (c := b) (rat_abs_le_iff.mp h).1
  rwa [Rat.sub_add_cancel, Rat.add_comm (-d) b, ← Rat.sub_eq_add_neg] at h1
private theorem r_abs_zero_eq {x : Rat} (h : x.abs = 0) : x = 0 := by
  have h1 := rat_le_abs x; have h2 := rat_neg_le_abs x; rw [h] at h1 h2
  exact Rat.le_antisymm h1 (by have h3 := Rat.neg_le_neg h2; rwa [Rat.neg_neg, Rat.neg_zero] at h3)
private theorem r_eq_of_abs_le_u64_mul {a b : Rat}
    (h : (a - b).abs ≤ u64 * (a - b).abs) : a = b := by
  have h0 : (a - b).abs = 0 := Rat.le_antisymm
    (Rat.not_lt.mp fun hgt => by
      have hpos : 0 < (1 - u64) * (a - b).abs := rat_mul_pos r_one_sub_u64_pos hgt
      rw [r_sub_mul, Rat.one_mul] at hpos
      have hle := r_sub_le h (Rat.le_refl (a := u64 * (a - b).abs))
      rw [Rat.sub_self] at hle
      exact Rat.not_le.mpr hpos hle)
    (rat_abs_nonneg _)
  have hd := congrArg (· + b) (r_abs_zero_eq h0)
  rwa [Rat.sub_add_cancel, Rat.zero_add] at hd
private theorem r_eq_zero_of_sq_le_zero {x : Rat} (h : ratSq x ≤ 0) : x = 0 := by
  have hsq : ratSq x.abs ≤ 0 := by rwa [rat_abs_sq]
  exact r_abs_zero_eq (Rat.le_antisymm
    (Rat.not_lt.mp fun hpos => Rat.not_le.mpr (rat_mul_pos hpos hpos) hsq)
    (rat_abs_nonneg x))
private theorem r_four_div_half_mul {ρ x : Rat} (hρ : 0 < ρ) :
    (4 / ρ) * ((ρ / 2) * x) = 2 * x := by
  have h4 : (4 : Rat) = 2 * 2 := Rat.natCast_mul 2 2
  rw [Rat.div_def 4, Rat.div_def ρ, h4,
    show (2 * 2) * ρ⁻¹ * (ρ * 2⁻¹ * x) = 2 * (ρ⁻¹ * ρ) * (2 * 2⁻¹) * x by ac_rfl,
    Rat.inv_mul_cancel ρ (r_ne_gt hρ), Rat.mul_inv_cancel 2 (by decide), Rat.mul_one, Rat.mul_one]

private theorem sgl_disj_block {P : UnifiedProb} {g' gF : Fin P.effNg} {k : Fin P.p}
    (hgg : g' ≠ gF) (hk0 : P.g0 g' ≤ k.val) (hk1 : k.val < P.g1 g') :
    ¬(P.g0 gF ≤ k.val ∧ k.val < P.g1 gF) := by
  intro hr
  have hle : ∀ u v : Fin (P.effNg + 1), u.val ≤ v.val → P.gPtr u ≤ P.gPtr v :=
    fun _ _ hab => fin_mono_of_adj P.gPtr (fun r => Nat.le_of_lt (P.hgPtrMono r)) hab
  have hne : g'.val ≠ gF.val := fun hv => hgg (Fin.ext hv)
  unfold UnifiedProb.g0 at hk0 hr; unfold UnifiedProb.g1 at hk1 hr
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.not_le_of_lt
      (Nat.lt_of_lt_of_le hk1 (hle g'.succ gF.castSucc (Nat.succ_le_of_lt hlt))) hr.1
  · exact Nat.not_le_of_lt
      (Nat.lt_of_lt_of_le hr.2 (hle gF.succ g'.castSucc (Nat.succ_le_of_lt hgt))) hk0

private theorem sgl_beta_dist_le {P : UnifiedProb} (gF : Fin P.effNg)
    {β β0 βFinal : RVec P.p}
    (hPre : ∀ c : Fin P.p, c.val < P.g0 gF → β c = βFinal c)
    (hPost : ∀ c : Fin P.p, P.g0 gF ≤ c.val → β c = β0 c) :
    normSq (vecSub βFinal β) ≤ normSq (vecSub βFinal β0) := by
  unfold normSq vecSub; refine finSum_le fun c => ?_
  by_cases hlt : c.val < P.g0 gF
  · rw [hPre c hlt, Rat.sub_self, r_sq_zero]; exact ratSq_nonneg _
  · rw [hPost c (Nat.le_of_not_lt hlt)]; exact Rat.le_refl

private theorem sgl_subgrad_widen {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    {lhs L D_cyc Δ2 B1 B2 ε_v : Rat}
    (hLnn : 0 ≤ L) (hLle : L ≤ R.L_max)
    (hD : 0 ≤ D_cyc) (hΔ : 0 ≤ Δ2) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hε : ε_v ≤ 2 * R.M_w * (R.T0_sgl / pow2Nat 100))
    (hsub : lhs ≥ -(1 / (2 * R.ρMin)) *
      ((4 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq R.L_corr) * (D_cyc + 2 * Δ2) +
       (4 * ratSq L) * (B1 + 2 * B2)) - ε_v) :
    lhs ≥ -(1 / (2 * R.ρMin)) *
      (4 * ((P.g1 gF - P.g0 gF : Nat) : Rat) *
         (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
       4 * ratSq R.L_max * (B1 + 2 * B2)) -
      2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
  have hLSq : ratSq L ≤ ratSq R.L_max := rat_sq_le_sq_of_abs_le
    (by rw [rat_abs_of_nn hLnn, rat_abs_of_nn (Rat.le_of_lt R.hLmaxPos)]; exact hLle)
  have hinvNN : 0 ≤ 1 / (2 * R.ρMin) :=
    rat_div_nonneg (by decide) (rat_mul_pos (by decide) R.hρMinPos)
  have hDnn : 0 ≤ D_cyc + 2 * Δ2 := r_an hD (r_mn (by decide) hΔ)
  have hBnn : 0 ≤ B1 + 2 * B2 := r_an hB1 (r_mn (by decide) hB2)
  have hterm1 : (4 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq R.L_corr) * (D_cyc + 2 * Δ2) ≤
      4 * ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) :=
    r_mr (r_ml (r_le_add_r (r_mn r_nn (ratSq_nonneg R.M_w))) (r_mn (by decide) r_nn)) hDnn
  have hterm2 : (4 * ratSq L) * (B1 + 2 * B2) ≤ 4 * ratSq R.L_max * (B1 + 2 * B2) :=
    r_mr (r_ml hLSq (by decide)) hBnn
  have hmul := r_ml (r_add_le hterm1 hterm2) hinvNN
  have hneg := Rat.neg_le_neg hmul
  rw [← Rat.neg_mul, ← Rat.neg_mul] at hneg
  exact r_tr (r_sub_le hneg hε) hsub

private theorem sgl_singleton_quad_term (a ρ b c lp ln gw z : Rat) :
    (a / 2) * ratSq (z - b) - c * (z - b) +
      (lp * ratPosPart z + ln * ratNegPart z + (ρ / 2) * ratSq z + gw * z.abs) =
    (((a + ρ) / 2) * ratSq z - (a * b + c) * z +
      (lp + gw) * ratPosPart z + (ln + gw) * ratNegPart z) +
      ((a / 2) * ratSq b + c * b) := by
  have habs := rat_posPart_add_negPart z
  have h1 : (a / 2) * ratSq (z - b) = (a / 2) * ratSq z - a * b * z + (a / 2) * ratSq b := by
    rw [r_sq_sub, Rat.mul_add, r_mul_sub]
    have hm : (a / 2) * (2 * z * b) = a * b * z := by
      rw [show (a / 2) * (2 * z * b) = (a / 2 * 2) * (b * z) by ac_rfl,
        r_div_mul_cancel (by decide : (2 : Rat) ≠ 0)]; ac_rfl
    rw [hm]
  rw [h1, r_mul_sub, ← habs, Rat.mul_add gw, r_add_div a ρ 2, Rat.add_mul (a / 2),
    Rat.add_mul (a * b) c z, Rat.add_mul lp gw, Rat.add_mul ln gw]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  ac_rfl

private theorem sgl_singleton_quad_excess {P : UnifiedProb} (gF : Fin P.effNg)
    (hkind : P.gKind gF = .groupSgl) {j0 : Fin P.p}
    (hsing : ∀ f : Fin P.p → Rat, rangeSum (P.g0 gF) (P.g1 gF) f = f j0)
    (hcurv : 0 < P.colSq j0 + P.rho j0)
    {β w βstar : RVec P.p} {sStar : Fin P.effNg → Rat} {tJ : Rat}
    (htJ : tJ = optClamp (P.lo j0) (P.hi j0)
      (ratSoftAsym (P.lamPos j0 + P.gWeight gF) (P.lamNeg j0 + P.gWeight gF)
        (P.colSq j0 * β j0 + P.corr β j0) / (P.colSq j0 + P.rho j0)))
    (hwJ0 : w j0 = tJ) (hstarBox : P.BoxFeas βstar) (hstarNorm : (βstar j0).abs ≤ sStar gF) :
    (P.colSq j0 / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - β j)) -
    rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - β j)) +
    P.blockPen gF βstar (sStar gF) -
    ((P.colSq j0 / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (w j - β j)) -
     rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (w j - β j)) +
     P.blockPen gF w tJ.abs) ≥
    (P.colSq j0 / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - w j)) +
    rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) - 0 := by
  unfold UnifiedProb.blockPen; rw [hkind]; simp only [hsing, hwJ0]; unfold UnifiedProb.penCoord
  have hlam : 0 ≤ (P.lamPos j0 + P.gWeight gF) + (P.lamNeg j0 + P.gWeight gF) :=
    r_an (r_an (P.hlamPos j0) (P.hgWeight gF)) (r_an (P.hlamNeg j0) (P.hgWeight gF))
  have hex := scalar_optClamped_soft_excess
    (lp := P.lamPos j0 + P.gWeight gF) (ln := P.lamNeg j0 + P.gWeight gF) hcurv hlam
    (P.hbox j0) (hstarBox j0) (g := P.colSq j0 * β j0 + P.corr β j0)
  rw [← htJ] at hex; dsimp only at hex
  have hgwS : P.gWeight gF * (βstar j0).abs ≤ P.gWeight gF * sStar gF :=
    r_ml hstarNorm (P.hgWeight gF)
  have h1 :
      (P.colSq j0 / 2) * ratSq (βstar j0 - β j0) - P.corr β j0 * (βstar j0 - β j0) +
        (P.lamPos j0 * ratPosPart (βstar j0) + P.lamNeg j0 * ratNegPart (βstar j0) +
          (P.rho j0 / 2) * ratSq (βstar j0) + P.gWeight gF * (βstar j0).abs) -
      ((P.colSq j0 / 2) * ratSq (tJ - β j0) - P.corr β j0 * (tJ - β j0) +
        (P.lamPos j0 * ratPosPart tJ + P.lamNeg j0 * ratNegPart tJ +
          (P.rho j0 / 2) * ratSq tJ + P.gWeight gF * tJ.abs)) ≤
      (P.colSq j0 / 2) * ratSq (βstar j0 - β j0) - P.corr β j0 * (βstar j0 - β j0) +
        (P.lamPos j0 * ratPosPart (βstar j0) + P.lamNeg j0 * ratNegPart (βstar j0) +
          (P.rho j0 / 2) * ratSq (βstar j0) + P.gWeight gF * sStar gF) -
      ((P.colSq j0 / 2) * ratSq (tJ - β j0) - P.corr β j0 * (tJ - β j0) +
        (P.lamPos j0 * ratPosPart tJ + P.lamNeg j0 * ratNegPart tJ +
          (P.rho j0 / 2) * ratSq tJ + P.gWeight gF * tJ.abs)) :=
    r_sub_le (r_al (r_al hgwS)) Rat.le_refl
  have hlEq :
      (P.colSq j0 / 2) * ratSq (βstar j0 - β j0) - P.corr β j0 * (βstar j0 - β j0) +
        (P.lamPos j0 * ratPosPart (βstar j0) + P.lamNeg j0 * ratNegPart (βstar j0) +
          (P.rho j0 / 2) * ratSq (βstar j0) + P.gWeight gF * (βstar j0).abs) -
      ((P.colSq j0 / 2) * ratSq (tJ - β j0) - P.corr β j0 * (tJ - β j0) +
        (P.lamPos j0 * ratPosPart tJ + P.lamNeg j0 * ratNegPart tJ +
          (P.rho j0 / 2) * ratSq tJ + P.gWeight gF * tJ.abs)) =
      (((P.colSq j0 + P.rho j0) / 2) * ratSq (βstar j0) -
        (P.colSq j0 * β j0 + P.corr β j0) * βstar j0 +
        (P.lamPos j0 + P.gWeight gF) * ratPosPart (βstar j0) +
        (P.lamNeg j0 + P.gWeight gF) * ratNegPart (βstar j0)) -
      (((P.colSq j0 + P.rho j0) / 2) * ratSq tJ -
        (P.colSq j0 * β j0 + P.corr β j0) * tJ +
        (P.lamPos j0 + P.gWeight gF) * ratPosPart tJ +
        (P.lamNeg j0 + P.gWeight gF) * ratNegPart tJ) := by
    rw [sgl_singleton_quad_term, sgl_singleton_quad_term, r_add_sub_add_r]
  rw [hlEq] at h1
  have hrhs : (P.colSq j0 / 2) * ratSq (βstar j0 - tJ) + (P.rho j0 / 2) * ratSq (βstar j0 - tJ) -
      0 = ((P.colSq j0 + P.rho j0) / 2) * ratSq (βstar j0 - tJ) := by
    rw [r_sub_zero, r_add_div, Rat.add_mul]
  rw [hrhs]; exact r_tr hex h1

/-! ## 1. Singleton SGL (`|g| = 1`) Pure Step -> `Tier2GroupStepOk` -/

private theorem sgl_singleton_inputs_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) {j0 : Fin P.p} (hg0 : P.g0 gF = j0.val)
    {cn2Ws betaWs rWs : List (BitVec 64)}
    (hcn2 : ColNorm2Tier2Ok P cn2Ws)
    (hβFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hβBd : ∀ c : Fin P.p, (f64ValRat (betaWs.getD c.val 0#64)).abs ≤ R.M_β)
    (hrDrift : ∀ i : Fin P.n,
      (f64ValRat (rWs.getD i.val 0#64) -
        P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤
        tier2DriftBound R (P.g0 gF))
    {gwW rhoJ lpJ lnJ loJ hiJ dotJ : BitVec 64}
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = P.rho j0)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos j0)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg j0)
    (hloD : decodeLoBound loJ = some (P.lo j0)) (hhiD : decodeHiBound hiJ = some (P.hi j0))
    (hdotF : f64IsFinite dotJ = true)
    (hdotErr : (f64ValRat dotJ - dot (P.col j0) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
      2 * (P.n : Rat) * u64 *
        finSum (fun i : Fin P.n => (P.X i j0 * f64ValRat (rWs.getD i.val 0#64)).abs) +
      2 * (P.n : Rat) * eta64) :
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    let oldB := betaWs.getD j0.val 0#64
    let lj2 := cn2Ws.getD j0.val 0#64
    let aJ := f64Add lj2 rhoJ
    let lj2b := f64Mul lj2 oldB
    let cJ := f64Add dotJ lj2b
    let lpEff := f64Add lpJ gwW
    let lnEff := f64Add lnJ gwW
    let newB := vsolvScalarProxStep cJ aJ lpEff lnEff loJ hiJ
    let tJ := optClamp (P.lo j0) (P.hi j0)
      (ratSoftAsym (P.lamPos j0 + P.gWeight gF) (P.lamNeg j0 + P.gWeight gF)
        (P.colSq j0 * β j0 + P.corr β j0) / (P.colSq j0 + P.rho j0))
    (UnpackedFloat.add .binary64 (unpackFloat .d lj2) (unpackFloat .d rhoJ)).isNaN = false ∧
    (UnpackedFloat.mul .binary64 (unpackFloat .d lj2) (unpackFloat .d oldB)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d dotJ) (unpackFloat .d lj2b)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d lpJ) (unpackFloat .d gwW)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d lnJ) (unpackFloat .d gwW)).isNaN = false ∧
    ProxInputsOptGood cJ aJ lpEff lnEff loJ hiJ ∧
    f64IsFinite newB = true ∧
    (loSat (P.lo j0) (f64ValRat newB) ∧ hiSat (P.hi j0) (f64ValRat newB)) ∧
    (f64ValRat newB - tJ).abs ≤ R.ε_blk := by
  intro β oldB lj2 aJ lj2b cJ lpEff lnEff newB tJ
  have hpow := tier2_pow2_bounds R
  have ⟨hMXb, _, hMβb, hMlamb, _, hMwb, hρMinb, _, _, _⟩ := R.hNoOverflow
  have hn20 := dim_le_pow2Z20_z P.hn.2
  have hcolLe : P.colSq j0 ≤ (P.n : Rat) * ratSq R.M_X := by
    unfold UnifiedProb.colSq normSq UnifiedProb.col
    rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_of_nn R.hMX]; exact R.hX i j0
  have ⟨hlj2F, hlj2NN, hlj2Err0⟩ := hcn2.2 j0
  have hlj2Err : (f64ValRat lj2 - P.colSq j0).abs ≤ R.δ_col := by
    unfold Tier2BlockRegime.δ_col
    have hm := r_ml hcolLe (r_mn (r_mn (by decide : (0 : Rat) ≤ 2) (r_nn (n := P.n))) r_u_nn)
    rw [show 2 * (P.n : Rat) * u64 * ((P.n : Rat) * ratSq R.M_X) =
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq R.M_X by ac_rfl] at hm
    exact r_tr hlj2Err0 (r_ar hm)
  have hρjLo := R.hrhoLo j0; have hρjHi := R.hrhoHi j0
  have hdExLe : P.colSq j0 + P.rho j0 ≤ R.c_max := by
    unfold Tier2BlockRegime.c_max; exact r_tr (r_add_le hcolLe hρjHi) (r_le_add_r R.hMw)
  have ⟨haJNN, haJNO⟩ := fadd_nearestOrOverflow hlj2F hrhoF
  have haJSumNN : 0 ≤ f64ValRat lj2 + f64ValRat rhoJ := by
    rw [hrhoV]; exact r_an hlj2NN (r_tr (Rat.le_of_lt R.hρMinPos) hρjLo)
  have haJSumLe : f64ValRat lj2 + f64ValRat rhoJ ≤ R.c_max + R.δ_col := by
    rw [hrhoV]
    have h1 := r_ar (c := P.rho j0) (r_le_of_abs_le hlj2Err)
    rw [show P.colSq j0 + R.δ_col + P.rho j0 = (P.colSq j0 + P.rho j0) + R.δ_col by ac_rfl] at h1
    exact r_tr h1 (r_ar hdExLe)
  have haJF : f64IsFinite aJ = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haJNO ?_
    rw [rat_abs_of_nn haJSumNN]
    have hsum := pow2Z_sum_le_z hpow.2.2.2.1 hpow.2.2.2.2.2.2.1 (k := 222) (c := 223)
      (by decide) (by decide) (by decide)
    exact pow2Z_le_lt_maxFinP_z (Rat.le_trans haJSumLe hsum) (by decide)
  have haJRel := fadd_exact_subnormal_relErr hlj2F hrhoF haJF
  rw [rat_abs_of_nn haJSumNN] at haJRel
  have haJLo : R.ρMin / 2 ≤ f64ValRat aJ := by
    have h1 : R.ρMin ≤ f64ValRat lj2 + f64ValRat rhoJ := by
      rw [hrhoV]; exact r_tr hρjLo (r_le_add_l hlj2NN)
    have h2 := r_ml h1 r_one_sub_u64_nn
    have h3 : (1 / 2 : Rat) * R.ρMin ≤ (1 - u64) * R.ρMin :=
      r_mr r_one_sub_u64_ge_half (Rat.le_of_lt R.hρMinPos)
    have hge := r_ge_of_abs_le haJRel
    rw [r_sub_mul_one] at hge
    rw [← r_mul_one_div, Rat.mul_comm]
    exact r_tr h3 (r_tr h2 hge)
  have haJPos : 0 < f64ValRat aJ := r_lt_le (rat_div_pos R.hρMinPos (by decide)) haJLo
  have haJErr : (f64ValRat aJ - (P.colSq j0 + P.rho j0)).abs ≤ R.δ_a_elit := by
    have htri := r_abs_tri (a := f64ValRat aJ) (b := f64ValRat lj2 + f64ValRat rhoJ)
      (c := P.colSq j0 + P.rho j0)
    rw [show f64ValRat lj2 + f64ValRat rhoJ - (P.colSq j0 + P.rho j0) =
        f64ValRat lj2 - P.colSq j0 by rw [hrhoV]; exact r_add_sub_add_r _ _ _] at htri
    have hm := r_ml haJSumLe r_u_nn
    have hcomb := r_tr htri (r_add_le (r_tr haJRel hm) hlj2Err)
    unfold Tier2BlockRegime.δ_a_elit
    have hd1 : R.δ_col ≤ (1 + u64) * R.δ_col := by
      have h := r_mr r_one_le_one_add_u64 R.δ_col_nonneg; rwa [Rat.one_mul] at h
    have hd2 : (1 + u64) * R.δ_col ≤ (1 + u64) * R.δ_col + u64 * R.c_max :=
      r_le_add_r (r_mn r_u_nn R.c_max_nonneg)
    have hd3 : (1 + u64) * R.δ_col + u64 * R.c_max ≤
        (1 + u64) * ((1 + u64) * R.δ_col + u64 * R.c_max) := by
      have hnn := r_an (r_mn r_one_add_u64_nn R.δ_col_nonneg) (r_mn r_u_nn R.c_max_nonneg)
      have h := r_mr r_one_le_one_add_u64 hnn; rwa [Rat.one_mul] at h
    rw [Rat.add_comm (u64 * (R.c_max + R.δ_col))] at hcomb
    exact r_tr hcomb (r_ar (r_tr hd1 (r_tr hd2 hd3)))
  have holdF : f64IsFinite oldB = true := hβFin j0
  have holdBd : (f64ValRat oldB).abs ≤ R.M_β := hβBd j0
  have ⟨hlj2bNN, hlj2bNO⟩ := fmul_nearestOrOverflow hlj2F holdF
  have hlj2Le : f64ValRat lj2 ≤ (P.n : Rat) * ratSq R.M_X + R.δ_col :=
    r_tr (r_le_of_abs_le hlj2Err) (r_ar hcolLe)
  have hlj2bF : f64IsFinite lj2b = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hlj2bNO ?_
    rw [rat_abs_mul, rat_abs_of_nn hlj2NN]
    have hMX2 := pow2Z_mul_le_z R.hMX R.hMX hMXb hMXb (c := 200) (by decide)
    have hnMX2 := pow2Z_mul_le_z r_nn (ratSq_nonneg R.M_X) hn20 hMX2 (c := 220) (by decide)
    have h1 := pow2Z_sum_le_z hnMX2 hpow.2.2.2.2.2.2.1 (k := 220) (c := 221)
      (by decide) (by decide) (by decide)
    have h2 := pow2Z_mul_le_z hlj2NN (rat_abs_nonneg _) (Rat.le_trans hlj2Le h1)
      (Rat.le_trans holdBd hMβb) (c := 321) (by decide)
    exact pow2Z_le_lt_maxFinP_z h2 (by decide)
  have hlj2bMix := fmul_mixedRnErr hlj2F holdF hlj2bF
  unfold MixedRnErr at hlj2bMix
  have hdiagErr : (f64ValRat lj2b - P.colSq j0 * β j0).abs ≤ R.δ_diag := by
    have htri := r_abs_tri (a := f64ValRat lj2b) (b := f64ValRat lj2 * f64ValRat oldB)
      (c := P.colSq j0 * β j0)
    have hsub : f64ValRat lj2 * f64ValRat oldB - P.colSq j0 * β j0 =
        (f64ValRat lj2 - P.colSq j0) * β j0 := (r_sub_mul _ _ _).symm
    rw [hsub, rat_abs_mul] at htri
    rw [rat_abs_mul, rat_abs_of_nn hlj2NN] at hlj2bMix
    have h1 := rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hlj2Err (hβBd j0)
    have h2 := rat_mul_le_mul_nn hlj2NN (rat_abs_nonneg _) hlj2Le holdBd
    have h3 := r_ml h2 r_u_nn
    have hcomb := r_tr htri (r_add_le (r_tr hlj2bMix (r_ar h3)) h1)
    unfold Tier2BlockRegime.δ_diag
    have heq : u64 * (((P.n : Rat) * ratSq R.M_X + R.δ_col) * R.M_β) + eta64 + R.δ_col * R.M_β =
        (1 + u64) * R.δ_col * R.M_β + u64 * (P.n : Rat) * ratSq R.M_X * R.M_β + eta64 := by
      rw [Rat.add_mul ((P.n : Rat) * ratSq R.M_X), Rat.mul_add u64, Rat.add_mul (1 : Rat),
        Rat.one_mul, Rat.add_mul R.δ_col]; ac_rfl
    rwa [heq] at hcomb
  have hrDrift' : ∀ i : Fin P.n, (f64ValRat (rWs.getD i.val 0#64) - P.res β i).abs ≤
      tier2DriftBound R j0.val := fun i => by rw [← hg0]; exact hrDrift i
  have hdotInfo := tier2_dot_precond_corr R (j := j0) (Nat.le_of_lt j0.isLt) hβBd hrDrift'
  have hdotDrift : (f64ValRat dotJ - P.corr β j0).abs ≤ R.δ_dot + R.δ_drift :=
    r_tr (r_abs_tri (b := dot (P.col j0) (fun i => f64ValRat (rWs.getD i.val 0#64))))
      (r_add_le (Rat.le_trans hdotErr hdotInfo.2.2.2) hdotInfo.2.2.1)
  let gEx := P.colSq j0 * β j0 + P.corr β j0
  have hgExAbs : gEx.abs ≤ R.M_g := by
    have htri := rat_abs_add_le (P.colSq j0 * β j0) (P.corr β j0)
    have hcolNN : 0 ≤ P.colSq j0 := normSq_nonneg _
    rw [rat_abs_mul, rat_abs_of_nn hcolNN] at htri
    have h1 := rat_mul_le_mul_nn hcolNN (rat_abs_nonneg _) hcolLe (hβBd j0)
    have h2 := P.corr_abs_le_of_bounds R.hMX R.hMy R.hMβ R.hX R.hy hβBd j0
    unfold Tier2BlockRegime.M_g Tier2BlockRegime.M_r
    exact r_tr htri (r_add_le h1 h2)
  have hcSumErr : (f64ValRat dotJ + f64ValRat lj2b - gEx).abs ≤
      R.δ_dot + R.δ_drift + R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat dotJ - P.corr β j0) (f64ValRat lj2b - P.colSq j0 * β j0)
    rw [r_sub_add_sub_comm] at htri
    exact r_tr htri (r_add_le hdotDrift hdiagErr)
  have hcSumAbs : (f64ValRat dotJ + f64ValRat lj2b).abs ≤
      R.M_g + R.δ_dot + R.δ_drift + R.δ_diag := by
    have h1 := r_tr (r_abs_le_of_diff (b := gEx)) (r_add_le hcSumErr hgExAbs)
    rwa [show R.δ_dot + R.δ_drift + R.δ_diag + R.M_g =
      R.M_g + R.δ_dot + R.δ_drift + R.δ_diag by ac_rfl] at h1
  have ⟨hcJNN, hcJNO⟩ := fadd_nearestOrOverflow hdotF hlj2bF
  have hcJF : f64IsFinite cJ = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hcJNO ?_
    have ha := pow2Z_sum_le_z hpow.2.2.2.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.1 (k := 314) (c := 315)
      (by decide) (by decide) (by decide)
    have hb := pow2Z_sum_le_z ha hpow.2.2.2.2.2.2.2.2.2.1 (k := 315) (c := 316)
      (by decide) (by decide) (by decide)
    have hc := pow2Z_sum_le_z hpow.2.2.2.2.1 hb (k := 344) (c := 345)
      (by decide) (by decide) (by decide)
    rw [show R.M_g + (R.δ_dot + R.δ_drift + R.δ_diag) =
      R.M_g + R.δ_dot + R.δ_drift + R.δ_diag by ac_rfl] at hc
    exact pow2Z_le_lt_maxFinP_z (r_tr hcSumAbs hc) (by decide)
  have hcJRel := fadd_exact_subnormal_relErr hdotF hlj2bF hcJF
  have hcJErr : (f64ValRat cJ - gEx).abs ≤ R.δ_c := by
    have htri := r_abs_tri (a := f64ValRat cJ) (b := f64ValRat dotJ + f64ValRat lj2b) (c := gEx)
    have hm := r_ml hcSumAbs r_u_nn
    have hcomb := r_tr htri (r_add_le (r_tr hcJRel hm) hcSumErr)
    unfold Tier2BlockRegime.δ_c
    have heq : u64 * (R.M_g + R.δ_dot + R.δ_drift + R.δ_diag) + (R.δ_dot + R.δ_drift + R.δ_diag) =
        (1 + u64) * (R.δ_dot + R.δ_drift + R.δ_diag) + u64 * R.M_g := by
      rw [show R.M_g + R.δ_dot + R.δ_drift + R.δ_diag =
        R.M_g + (R.δ_dot + R.δ_drift + R.δ_diag) by ac_rfl,
        Rat.mul_add u64, Rat.add_mul (1 : Rat), Rat.one_mul]; ac_rfl
    rwa [heq] at hcomb
  have hcJAbs : (f64ValRat cJ).abs ≤ R.M_g + R.δ_c := by
    have h := r_tr (r_abs_le_of_diff (b := gEx)) (r_add_le hcJErr hgExAbs)
    rwa [Rat.add_comm] at h
  have hgwHi := R.hgwHi gF; have hgwNN := P.hgWeight gF
  have hlpHi := (R.hlam j0).1; have hlnHi := (R.hlam j0).2
  have hlpNN := P.hlamPos j0; have hlnNN := P.hlamNeg j0
  have ⟨hlpEffNN, hlpEffNO⟩ := fadd_nearestOrOverflow hlpF hgwF
  have hlpEffF : f64IsFinite lpEff = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hlpEffNO ?_
    rw [hlpV, hgwV, rat_abs_of_nn (r_an hlpNN hgwNN)]
    exact pow2Z_le_lt_maxFinP_z
      (Rat.le_trans (r_add_le hlpHi hgwHi)
        (pow2Z_sum_le_z hMlamb hMwb (k := 100) (c := 101) (by decide) (by decide) (by decide)))
      (by decide)
  have hlpEffRel := fadd_exact_subnormal_relErr hlpF hgwF hlpEffF
  rw [hlpV, hgwV, rat_abs_of_nn (r_an hlpNN hgwNN)] at hlpEffRel
  have hlpEffErr : (f64ValRat lpEff - (P.lamPos j0 + P.gWeight gF)).abs ≤
      u64 * (R.M_lam + R.M_w) :=
    Rat.le_trans hlpEffRel (r_ml (r_add_le hlpHi hgwHi) r_u_nn)
  have hlpEffValNN : 0 ≤ f64ValRat lpEff := by
    have hge := r_ge_of_abs_le hlpEffRel; rw [r_sub_mul_one] at hge
    exact r_tr (r_mn r_one_sub_u64_nn (r_an hlpNN hgwNN)) hge
  have ⟨hlnEffNN, hlnEffNO⟩ := fadd_nearestOrOverflow hlnF hgwF
  have hlnEffF : f64IsFinite lnEff = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hlnEffNO ?_
    rw [hlnV, hgwV, rat_abs_of_nn (r_an hlnNN hgwNN)]
    exact pow2Z_le_lt_maxFinP_z
      (Rat.le_trans (r_add_le hlnHi hgwHi)
        (pow2Z_sum_le_z hMlamb hMwb (k := 100) (c := 101) (by decide) (by decide) (by decide)))
      (by decide)
  have hlnEffRel := fadd_exact_subnormal_relErr hlnF hgwF hlnEffF
  rw [hlnV, hgwV, rat_abs_of_nn (r_an hlnNN hgwNN)] at hlnEffRel
  have hlnEffErr : (f64ValRat lnEff - (P.lamNeg j0 + P.gWeight gF)).abs ≤
      u64 * (R.M_lam + R.M_w) :=
    Rat.le_trans hlnEffRel (r_ml (r_add_le hlnHi hgwHi) r_u_nn)
  have hlnEffValNN : 0 ≤ f64ValRat lnEff := by
    have hge := r_ge_of_abs_le hlnEffRel; rw [r_sub_mul_one] at hge
    exact r_tr (r_mn r_one_sub_u64_nn (r_an hlnNN hgwNN)) hge
  have hcBd420 : (f64ValRat cJ).abs ≤ pow2Z 420 := by
    have h1 := pow2Z_sum_le_z hpow.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.2.1 (k := 344) (c := 345)
      (by decide) (by decide) (by decide)
    exact Rat.le_trans hcJAbs (Rat.le_trans h1 (pow2Z_le_of_le (by decide)))
  have hdivBd800 : (1 + u64) * (f64ValRat cJ).abs / f64ValRat aJ ≤ pow2Z 800 := by
    have hρ51 : pow2Z (-51) ≤ f64ValRat aJ := by
      have h50 : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
      have hhalf : pow2Z (-51) = pow2Z (-50) / 2 := by
        rw [h50, Rat.mul_comm, Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0)]
      rw [hhalf]
      exact r_tr (rat_div_le_div_of_nonneg_right hρMinb (by decide : (0 : Rat) < 2)) haJLo
    rw [rat_div_le_iff haJPos]
    have hnum : (1 + u64) * (f64ValRat cJ).abs ≤ pow2Z 421 := by
      have h1u : 1 + u64 ≤ pow2Z (1 : Nat) := by
        rw [pow2Z_nat_eq 1]; exact r_one_add_u64_le_two
      exact pow2Z_mul_le_z r_one_add_u64_nn (rat_abs_nonneg _) h1u hcBd420 (c := 421) (by decide)
    have hrhs : pow2Z 749 ≤ pow2Z 800 * f64ValRat aJ := by
      have h1 := r_ml hρ51 (Rat.le_of_lt (pow2Z_pos 800))
      rw [← pow2Z_add] at h1; exact h1
    exact r_tr hnum (r_tr (pow2Z_le_of_le (show (421 : Int) ≤ 749 by decide)) hrhs)
  have hdPos : 0 < P.colSq j0 + P.rho j0 :=
    r_lt_le R.hρMinPos (r_tr hρjLo (r_le_add_l (normSq_nonneg _)))
  have hprox := vsolvScalarProxStep_opt_err hcJF haJF hlpEffF hlnEffF hloD hhiD (P.hbox j0)
    hlpEffValNN hlnEffValNN (r_an (r_an hlpNN hgwNN) (r_an hlnNN hgwNN)) haJPos hdPos
    hcJErr haJErr hlpEffErr hlnEffErr hcBd420 hdivBd800
  rcases hprox with ⟨hGood, hnewF, hnewSat, hnewErr0⟩
  have hnewErrElit : (f64ValRat newB - tJ).abs ≤ R.ε_elit := by
    let sC := ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)
    let sEx := ratSoftAsym (P.lamPos j0 + P.gWeight gF) (P.lamNeg j0 + P.gWeight gF) gEx
    have hsCLe : sC.abs ≤ R.M_g + R.δ_c :=
      Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le hlpEffValNN hlnEffValNN) hcJAbs
    have hsExLe : sEx.abs ≤ R.M_g :=
      Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le (r_an hlpNN hgwNN) (r_an hlnNN hgwNN)) hgExAbs
    have hρ2Pos : 0 < R.ρMin / 2 := rat_div_pos R.hρMinPos (by decide)
    have hinv1 := rat_one_div_le_one_div hρ2Pos haJLo
    have hinv2 := rat_one_div_le_one_div (rat_mul_pos hρ2Pos R.hρMinPos)
      (rat_mul_le_mul_nn (Rat.le_of_lt hρ2Pos) (Rat.le_of_lt R.hρMinPos) haJLo
        (r_tr hρjLo (r_le_add_l (normSq_nonneg (P.col j0)))))
    have hcomb1 : (1 + u64) * u64 * sC.abs / f64ValRat aJ + u64 * sC.abs / f64ValRat aJ +
        (R.δ_c + u64 * (R.M_lam + R.M_w)) / f64ValRat aJ ≤
        ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit + u64 * (R.M_lam + R.M_w)) /
          (R.ρMin / 2) := by
      have h2uNN : 0 ≤ 2 + u64 := r_an (by decide) r_u_nn
      have hnum : (2 + u64) * u64 * sC.abs + R.δ_c + u64 * (R.M_lam + R.M_w) ≤
          (2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit + u64 * (R.M_lam + R.M_w) := by
        have hm := r_ml hsCLe (r_mn h2uNN r_u_nn)
        exact r_ar (r_tr (r_ar hm) (r_le_add_r R.δ_lam_elit_nonneg))
      have h1 := rat_div_le_div_of_nonneg_right hnum haJPos
      have hnumNN : 0 ≤ (2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit +
          u64 * (R.M_lam + R.M_w) :=
        r_an (r_an (r_an (r_mn (r_mn h2uNN r_u_nn) (r_an R.M_g_nonneg R.δ_c_nonneg))
          R.δ_c_nonneg) R.δ_lam_elit_nonneg) (r_mn r_u_nn (r_an R.hMlam R.hMw))
      have h2 := r_ml hinv1 hnumNN
      rw [r_mul_one_div, r_mul_one_div] at h2
      have hadd : (1 + u64) * u64 * sC.abs / f64ValRat aJ + u64 * sC.abs / f64ValRat aJ +
          (R.δ_c + u64 * (R.M_lam + R.M_w)) / f64ValRat aJ =
          ((2 + u64) * u64 * sC.abs + R.δ_c + u64 * (R.M_lam + R.M_w)) / f64ValRat aJ := by
        rw [← r_add_div, ← r_add_div]
        have hcoef : (1 + u64) * u64 * sC.abs + u64 * sC.abs = (2 + u64) * u64 * sC.abs := by
          rw [show (2 : Rat) = 1 + 1 from Rat.natCast_add 1 1,
            show (1 + 1 + u64) * u64 * sC.abs = ((1 + u64) + 1) * (u64 * sC.abs) by ac_rfl,
            Rat.add_mul (1 + u64) 1, Rat.one_mul]; ac_rfl
        rw [hcoef, Rat.add_assoc]
      rw [hadd]; exact Rat.le_trans h1 h2
    have hcomb2 : sEx.abs * R.δ_a_elit / (f64ValRat aJ * (P.colSq j0 + P.rho j0)) ≤
        R.M_g * R.δ_a_elit / ((R.ρMin / 2) * R.ρMin) := by
      have h1 := rat_div_le_div_of_nonneg_right (r_mr hsExLe R.δ_a_elit_nonneg)
        (rat_mul_pos haJPos hdPos)
      have h2 := r_ml hinv2 (r_mn R.M_g_nonneg R.δ_a_elit_nonneg)
      rw [r_mul_one_div, r_mul_one_div] at h2; exact Rat.le_trans h1 h2
    unfold Tier2BlockRegime.ε_elit
    exact r_tr hnewErr0 (r_ar (r_add_le hcomb1 hcomb2))
  exact ⟨haJNN, hlj2bNN, hcJNN, hlpEffNN, hlnEffNN, hGood, hnewF, hnewSat,
    Rat.le_trans hnewErrElit (sgl_ε_elit_le_blk R)⟩

/-- Pure discharge of singleton SGL (`g1 - g0 = 1`, `0 < gw`) delivering the complete
`Tier2GroupStepOk` postcondition! -/
public theorem sgl_singleton_step_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    {j0 : Fin P.p} (hg0 : P.g0 gF = j0.val) (hg1 : P.g1 gF = j0.val + 1)
    {cn2Ws betaWs rWs : List (BitVec 64)}
    (hcn2 : ColNorm2Tier2Ok P cn2Ws)
    (hβFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hrDrift : ∀ i : Fin P.n,
      (f64ValRat (rWs.getD i.val 0#64) -
        P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤
        tier2DriftBound R (P.g0 gF))
    {s : Fin P.effNg → Rat} (hHead : Tier2Headroom R (P.g1 gF - P.g0 gF) 1
      (fun c => f64ValRat (betaWs.getD c.val 0#64)) s)
    {gwW rhoJ lpJ lnJ loJ hiJ dotJ : BitVec 64}
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = P.rho j0)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos j0)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg j0)
    (hloD : decodeLoBound loJ = some (P.lo j0)) (hhiD : decodeHiBound hiJ = some (P.hi j0))
    (hdotF : f64IsFinite dotJ = true)
    (hdotErr : (f64ValRat dotJ - dot (P.col j0) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
      2 * (P.n : Rat) * u64 *
        finSum (fun i : Fin P.n => (P.X i j0 * f64ValRat (rWs.getD i.val 0#64)).abs) +
      2 * (P.n : Rat) * eta64) :
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    let oldB := betaWs.getD j0.val 0#64
    let lj2 := cn2Ws.getD j0.val 0#64
    let aJ := f64Add lj2 rhoJ
    let lj2b := f64Mul lj2 oldB
    let cJ := f64Add dotJ lj2b
    let lpEff := f64Add lpJ gwW
    let lnEff := f64Add lnJ gwW
    let newB := vsolvScalarProxStep cJ aJ lpEff lnEff loJ hiJ
    let diff := f64Sub newB oldB
    let tJ := optClamp (P.lo j0) (P.hi j0)
      (ratSoftAsym (P.lamPos j0 + P.gWeight gF) (P.lamNeg j0 + P.gWeight gF)
        (P.colSq j0 * β j0 + P.corr β j0) / (P.colSq j0 + P.rho j0))
    ((UnpackedFloat.add .binary64 (unpackFloat .d lj2) (unpackFloat .d rhoJ)).isNaN = false ∧
     (UnpackedFloat.mul .binary64 (unpackFloat .d lj2) (unpackFloat .d oldB)).isNaN = false ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d dotJ) (unpackFloat .d lj2b)).isNaN = false ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d lpJ) (unpackFloat .d gwW)).isNaN = false ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d lnJ) (unpackFloat .d gwW)).isNaN = false ∧
     (UnpackedFloat.sub .binary64 (unpackFloat .d newB) (unpackFloat .d oldB)).isNaN = false) ∧
    ProxInputsOptGood cJ aJ lpEff lnEff loJ hiJ ∧
    f64IsFinite newB = true ∧ f64IsFinite diff = true ∧
    (f64ValRat diff = 0 → f64ValRat newB = f64ValRat oldB) ∧
    (f64ValRat newB).abs ≤ R.M_β ∧
    (∀ betaWs' : List (BitVec 64),
      (∀ c : Fin P.p, c.val ≠ j0.val → betaWs'.getD c.val 0#64 = betaWs.getD c.val 0#64) →
      f64IsFinite (betaWs'.getD j0.val 0#64) = true →
      f64ValRat (betaWs'.getD j0.val 0#64) = f64ValRat newB →
      let β' : RVec P.p := fun c => f64ValRat (betaWs'.getD c.val 0#64)
      (∀ c : Fin P.p, f64IsFinite (betaWs'.getD c.val 0#64) = true) ∧
      P.BoxFeas β' ∧
      let s' : Fin P.effNg → Rat := P.setNorm s gF (β' j0).abs
      let wBlk : RVec P.p := setCoord β j0 tJ
      let sw_g : Rat := tJ.abs
      P.NormBounds β' s' ∧
      (∀ g' : Fin P.effNg, g' ≠ gF → s' g' = s g') ∧
      (0 ≤ sw_g ∧ P.blockNormSq gF wBlk ≤ ratSq sw_g) ∧
      (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
        (wBlk c).abs ≤ R.M_β ∧ loSat (P.lo c) (wBlk c) ∧ hiSat (P.hi c) (wBlk c) ∧
        (β' c - wBlk c).abs ≤ R.ε_blk) ∧
      (P.gKind gF = .groupSgl →
        s' gF - sw_g ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j => (β' j - wBlk j).abs)) ∧
      P.unifiedObj β' s' ≤
        P.unifiedObj β s + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk +
        2 * R.M_w * (R.T0_sgl / pow2Nat 100) ∧
      P.blockNormSq gF (vecSub β' β) ≤
        (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj β' s') +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) +
        (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ∧
      ∀ (β0 βFinal w : RVec P.p) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
        (∀ c : Fin P.p, c.val < P.g0 gF → β c = βFinal c) →
        (∀ c : Fin P.p, P.g0 gF ≤ c.val → β c = β0 c) →
        (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
          βFinal c = β' c ∧ w c = wBlk c) →
        P.BoxFeas βstar → P.NormBounds βstar sStar →
        let D_cyc := normSq (vecSub βFinal β0)
        let Δ2 := normSq (vecSub βFinal w)
        let sz : Rat := ((P.g1 gF - P.g0 gF : Nat) : Rat)
        P.blockPen gF βstar (sStar gF) - P.blockPen gF w sw_g -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr w j * (βstar j - w j)) ≥
          -(1 / (2 * R.ρMin)) *
            (4 * sz * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
             4 * ratSq R.L_max *
               (P.blockNormSq gF (vecSub β' β) + 2 * P.blockNormSq gF (vecSub βFinal w))) -
            2 * R.M_w * (R.T0_sgl / pow2Nat 100)) := by
  intro β oldB lj2 aJ lj2b cJ lpEff lnEff newB diff tJ
  have hMβb := R.hNoOverflow.2.2.1
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β := fun c => tier2Headroom_abs_le hHead c
  obtain ⟨haJNN, hlj2bNN, hcJNN, hlpEffNN, hlnEffNN, hGood, hnewF, hnewSat, hnewErrBlk⟩ :=
    sgl_singleton_inputs_pure R gF hg0 hcn2 hβFin hβBd hrDrift hgwF hgwV hrhoF hrhoV hlpF hlpV
      hlnF hlnV hloD hhiD hdotF hdotErr
  have hcolLe : P.colSq j0 ≤ (P.n : Rat) * ratSq R.M_X := by
    unfold UnifiedProb.colSq normSq UnifiedProb.col
    rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_of_nn R.hMX]; exact R.hX i j0
  have hcurv : 0 < P.colSq j0 + P.rho j0 :=
    r_lt_le R.hρMinPos (r_tr (R.hrhoLo j0) (r_le_add_l (normSq_nonneg _)))
  have hsing : ∀ (f : Fin P.p → Rat), rangeSum (P.g0 gF) (P.g1 gF) f = f j0 := fun f => by
    unfold rangeSum
    have hc : finSum (fun k : Fin P.p => if P.g0 gF ≤ k.val ∧ k.val < P.g1 gF then f k else 0) =
        finSum (fun k : Fin P.p => if k = j0 then f j0 else 0) :=
      finSum_congr fun k => by
        by_cases hkj : k = j0
        · subst hkj; simp only [hg0, hg1, Nat.le_refl, Nat.lt_succ_self, and_self, ↓reduceIte]
        · have hne : k.val ≠ j0.val := fun hv => hkj (Fin.ext hv)
          have hnot : ¬(P.g0 gF ≤ k.val ∧ k.val < P.g1 gF) := by
            rw [hg0, hg1]; intro ⟨h1, h2⟩; exact hne (Nat.le_antisymm (Nat.le_of_lt_succ h2) h1)
          simp only [hkj, hnot, ↓reduceIte]
    rw [hc, finSum_ite_eq]
  have hsGeBeta : (β j0).abs ≤ s gF := by
    have ⟨hsNN, hsSq⟩ := hHead.2.1 gF
    have hsSq' : ratSq (β j0) ≤ ratSq (s gF) := by
      have h1 := hsing (fun j => ratSq (β j))
      change rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j)) ≤ ratSq (s gF) at hsSq
      rwa [h1] at hsSq
    exact rat_abs_le_of_sq_le hsNN hsSq'
  let wBlk : RVec P.p := setCoord β j0 tJ
  let sw : Fin P.effNg → Rat := P.setNorm s gF tJ.abs
  have hsetId : setCoord β j0 (β j0) = β := funext fun k => by
    unfold setCoord; by_cases hk : k = j0 <;> simp only [hk, ↓reduceIte]
  have hobjβLe : P.unifiedObj (setCoord β j0 (β j0)) (P.setNorm s gF (β j0).abs) ≤
      P.unifiedObj β s := by
    rw [hsetId]; unfold UnifiedProb.unifiedObj
    have hpenLe : finSum (fun g' => P.blockPen g' β (P.setNorm s gF (β j0).abs g')) ≤
        finSum (fun g' => P.blockPen g' β (s g')) := finSum_le fun g' => by
      by_cases hgg : g' = gF
      · subst hgg; unfold UnifiedProb.blockPen UnifiedProb.setNorm; simp only [hkind, ↓reduceIte]
        exact r_al (r_ml hsGeBeta (P.hgWeight g'))
      · unfold UnifiedProb.setNorm; simp only [hgg, ↓reduceIte]; exact Rat.le_refl
    exact r_al hpenLe
  have hexBeta := P.sgl_singleton_quadratic_excess gF hkind hg0 hg1 hcurv β s (hHead.1 j0)
  have hwObjLe : P.unifiedObj wBlk sw + ((P.colSq j0 + P.rho j0) / 2) * ratSq (β j0 - tJ) ≤
      P.unifiedObj β s := r_tr (r_add_le_of_le_sub hexBeta) hobjβLe
  have hNormSet : ∀ (x : Rat),
      P.NormBounds (setCoord β j0 x) (P.setNorm s gF x.abs) := fun x g' => by
    by_cases hgg : g' = gF
    · subst hgg; unfold UnifiedProb.setNorm; simp only [↓reduceIte]
      refine ⟨rat_abs_nonneg x, ?_⟩
      change rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (setCoord β j0 x j)) ≤ ratSq x.abs
      rw [hsing (fun j => ratSq (setCoord β j0 x j))]; unfold setCoord
      simp only [↓reduceIte, rat_abs_sq]; exact Rat.le_refl
    · unfold UnifiedProb.setNorm; simp only [hgg, ↓reduceIte]
      have hcongr : rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (setCoord β j0 x j)) =
          rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β j)) :=
        rangeSum_congr fun k hk0 hk1 => by
          have hkj : k ≠ j0 := fun heq => by
            subst heq
            exact sgl_disj_block hgg hk0 hk1 ⟨hg0 ▸ Nat.le_refl _, hg1 ▸ Nat.lt_succ_self _⟩
          unfold setCoord; simp only [hkj, ↓reduceIte]
      change 0 ≤ s g' ∧ rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (setCoord β j0 x j)) ≤
        ratSq (s g')
      rw [hcongr]; exact hHead.2.1 g'
  have hsz1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) = 1 := by
    have : P.g1 gF - P.g0 gF = 1 := by rw [hg0, hg1, Nat.add_sub_cancel_left]
    rw [this]; rfl
  have hVirtNN : 0 ≤ 2 * R.M_w * (R.T0_sgl / pow2Nat 100) :=
    r_mn (r_mn (by decide) R.hMw) (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100))
  have hqNN : 0 ≤ ((P.colSq j0 + P.rho j0) / 2) * ratSq (β j0 - tJ) :=
    r_mn (rat_div_nonneg (Rat.le_of_lt hcurv) (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (β j0 - tJ))
  have hHead1 : P.unifiedObj β s + R.E_step_blk + 2 * R.M_w * (R.T0_sgl / pow2Nat 100) ≤
      (R.ρMin / 2) * ratSq R.M_β := by
    have h1 := hHead.2.2; have hcast1 : ((1 : Nat) : Rat) = 1 := rfl
    rwa [hsz1, hcast1, Rat.one_mul, Rat.one_mul] at h1
  have hwBd : ∀ c : Fin P.p, (wBlk c).abs ≤ R.M_β := by
    have hwObjBd : P.unifiedObj wBlk sw ≤ (R.ρMin / 2) * ratSq R.M_β :=
      r_tr (r_le_add_r hqNN) (r_tr hwObjLe (r_tr (r_le_add_r R.E_step_blk_nonneg)
        (r_tr (r_le_add_r hVirtNN) hHead1)))
    exact P.abs_le_of_unifiedObj_le R.hρMinPos R.hrhoLo R.hMβ (hNormSet tJ) hwObjBd
  let βN : RVec P.p := setCoord β j0 (f64ValRat newB)
  let sN : Fin P.effNg → Rat := P.setNorm s gF (f64ValRat newB).abs
  have hcolLeLmax : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) ≤ R.L_max := by
    rw [hsing]
    have hpGe1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have h0 : 0 ≤ (P.n : Rat) * ratSq R.M_X := r_mn r_nn (ratSq_nonneg R.M_X)
    have h1 : (P.n : Rat) * ratSq R.M_X ≤ (P.p : Rat) * ((P.n : Rat) * ratSq R.M_X) := by
      have h := r_mr hpGe1 h0; rwa [Rat.one_mul] at h
    have h2 : (P.p : Rat) * ((P.n : Rat) * ratSq R.M_X) ≤
        64 * (P.n : Rat) * (P.p : Rat) * ratSq R.M_X := by
      have h := r_mr (by decide : (1 : Rat) ≤ 64) (r_mn (r_nn (n := P.p)) h0)
      rw [Rat.one_mul, show (64 : Rat) * ((P.p : Rat) * ((P.n : Rat) * ratSq R.M_X)) =
        64 * (P.n : Rat) * (P.p : Rat) * ratSq R.M_X by ac_rfl] at h
      exact h
    exact r_tr hcolLe (r_tr h1 (r_tr h2 (r_tr (r_le_add_r (r_mn (by decide) r_nn)) R.hLmaxGe)))
  have hlipN := P.sgl_block_obj_lipschitz_excess gF R.hMX R.hMy R.hMβ R.hMlam R.hMρ R.hMw
    R.ε_blk_nonneg R.hX R.hy R.hlam R.hrhoHi (R.hgwHi gF) hcolLeLmax
    (γ := βN) (w := wBlk) (sγ := sN) (sw := sw)
    (fun j hnot => by
      have hne : j ≠ j0 := fun h => by
        subst h; exact hnot ⟨hg0 ▸ Nat.le_refl _, hg1 ▸ Nat.lt_succ_self _⟩
      dsimp only [βN, wBlk]; unfold setCoord; simp only [hne, ↓reduceIte])
    (fun g' hne => by dsimp only [sN, sw]; unfold UnifiedProb.setNorm; simp only [hne, ↓reduceIte])
    hwBd
    (fun j => by
      by_cases hkj : j = j0
      · rw [hkj]; dsimp only [βN, wBlk]; unfold setCoord; simp only [↓reduceIte]; exact hnewErrBlk
      · dsimp only [βN, wBlk]; unfold setCoord
        simp only [hkj, ↓reduceIte, Rat.sub_self, r_abs_zero]; exact R.ε_blk_nonneg)
    (fun _ => by
      dsimp only [sN, sw]; unfold UnifiedProb.setNorm UnifiedProb.blockL1 vecSub
      simp only [↓reduceIte]; rw [hsing (fun j => (βN j - wBlk j).abs)]
      dsimp only [βN, wBlk]; unfold setCoord; simp only [↓reduceIte]
      exact Rat.le_trans (rat_le_abs _) (rat_abs_sub_abs_le (f64ValRat newB) tJ))
  have hlipN' : P.unifiedObj βN sN - P.unifiedObj wBlk sw ≤ R.E_step_blk := by
    dsimp only at hlipN; rw [hsz1, Rat.one_mul, Rat.one_mul] at hlipN
    exact hlipN
  have hObjNLe : P.unifiedObj βN sN ≤ P.unifiedObj β s + R.E_step_blk :=
    r_tr (Rat.sub_right_le_iff_le_add.mp hlipN')
      (by rw [Rat.add_comm]; exact r_ar (r_tr (r_le_add_r hqNN) hwObjLe))
  have hnewAbs : (f64ValRat newB).abs ≤ R.M_β := by
    have hObjN : P.unifiedObj βN sN ≤ (R.ρMin / 2) * ratSq R.M_β :=
      r_tr hObjNLe (r_tr (r_le_add_r hVirtNN) hHead1)
    have h := P.abs_le_of_unifiedObj_le R.hρMinPos R.hrhoLo R.hMβ
      (hNormSet (f64ValRat newB)) hObjN j0
    unfold setCoord at h; simp only [↓reduceIte] at h; exact h
  have holdF : f64IsFinite oldB = true := hβFin j0
  have holdBd : (f64ValRat oldB).abs ≤ R.M_β := hβBd j0
  have ⟨hdiffNN, hdiffNO⟩ := fsub_nearestOrOverflow hnewF holdF
  have hdiffF : f64IsFinite diff = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hdiffNO ?_
    have htri := rat_abs_add_le (f64ValRat newB) (-f64ValRat oldB)
    rw [← Rat.sub_eq_add_neg, rat_abs_neg] at htri
    have h2M : (f64ValRat newB - f64ValRat oldB).abs ≤ 2 * R.M_β := by
      rw [r_two_mul]; exact r_tr htri (r_add_le hnewAbs holdBd)
    exact pow2Z_le_lt_maxFinP_z
      (Rat.le_trans h2M (pow2Z_two_mul_le_z hMβb (c := 101) (by decide))) (by decide)
  have hdiffZ : f64ValRat diff = 0 → f64ValRat newB = f64ValRat oldB := by
    intro h0
    have hrel := fsub_exact_subnormal_relErr hnewF holdF hdiffF
    rw [h0, r_zero_sub, rat_abs_neg] at hrel
    exact r_eq_of_abs_le_u64_mul hrel
  refine ⟨⟨haJNN, hlj2bNN, hcJNN, hlpEffNN, hlnEffNN, hdiffNN⟩, hGood, hnewF, hdiffF, hdiffZ,
    hnewAbs, ?_⟩
  intro betaWs' hOut hJ0F hJ0V β'
  have hβ'Eq : β' = βN := funext fun c => by
    dsimp only [β', βN, β]; unfold setCoord
    by_cases hc : c = j0
    · rw [hc]; simp only [↓reduceIte]; exact hJ0V
    · have hne : c.val ≠ j0.val := fun hv => hc (Fin.ext hv)
      simp only [hc, ↓reduceIte, hOut c hne]
  have hFin' : ∀ c : Fin P.p, f64IsFinite (betaWs'.getD c.val 0#64) = true := fun c => by
    by_cases hc : c.val = j0.val
    · rw [hc]; exact hJ0F
    · rw [hOut c hc]; exact hβFin c
  have hBox' : P.BoxFeas β' := fun c => by
    rw [hβ'Eq]; dsimp only [βN]; unfold setCoord
    by_cases hc : c = j0
    · rw [hc]; simp only [↓reduceIte]; exact hnewSat
    · simp only [hc, ↓reduceIte]; exact hHead.1 c
  have hs'Eq : P.setNorm s gF (β' j0).abs = sN := by
    rw [hβ'Eq]; dsimp only [sN, βN]; unfold setCoord; simp only [↓reduceIte]
  refine ⟨hFin', hBox', ?_,
    fun g' hne => by unfold UnifiedProb.setNorm; simp only [hne, ↓reduceIte],
    ⟨rat_abs_nonneg tJ, by
      unfold UnifiedProb.blockNormSq; rw [hsing (fun j => ratSq (wBlk j))]
      dsimp only [wBlk]; unfold setCoord; simp only [↓reduceIte, rat_abs_sq]; exact Rat.le_refl⟩,
    fun c hc0 hc1 => by
      have hcj : c = j0 :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ (by rwa [hg1] at hc1)) (hg0 ▸ hc0))
      rw [hcj]; refine ⟨hwBd j0, ?_, ?_, ?_⟩
      · unfold setCoord; simp only [↓reduceIte]; exact (optClamp_sat (P.hbox j0) _).1
      · unfold setCoord; simp only [↓reduceIte]; exact (optClamp_sat (P.hbox j0) _).2
      · rw [hβ'Eq]; dsimp only [βN, wBlk]; unfold setCoord; simp only [↓reduceIte]
        exact hnewErrBlk,
    fun _ => by
      rw [hs'Eq, hβ'Eq]; dsimp only [sN, βN, wBlk]; unfold UnifiedProb.setNorm
      simp only [↓reduceIte]
      rw [hsing (fun j => (setCoord β j0 (f64ValRat newB) j - setCoord β j0 tJ j).abs)]
      unfold setCoord; simp only [↓reduceIte]
      exact Rat.le_trans (rat_le_abs _) (rat_abs_sub_abs_le (f64ValRat newB) tJ),
    ?_, ?_, ?_⟩
  · rw [hs'Eq, hβ'Eq]; exact hNormSet (f64ValRat newB)
  · rw [hs'Eq, hβ'Eq, hsz1, Rat.one_mul]
    exact r_tr hObjNLe (r_le_add_r hVirtNN)
  · rw [hs'Eq, hβ'Eq, hsz1, Rat.one_mul]
    unfold UnifiedProb.blockNormSq vecSub
    rw [hsing (fun j => ratSq (βN j - β j))]; dsimp only [βN]; unfold setCoord
    simp only [↓reduceIte]
    have htri := rat_sq_add_le_two_mul (f64ValRat newB - tJ) (tJ - β j0)
    rw [r_sub_add, r_sq_sub_comm tJ (β j0)] at htri
    have hsqE : ratSq (f64ValRat newB - tJ) ≤ ratSq R.ε_blk :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn R.ε_blk_nonneg]; exact hnewErrBlk)
    have hρ2 : (R.ρMin / 2) * ratSq (β j0 - tJ) ≤ P.unifiedObj β s - P.unifiedObj wBlk sw := by
      have hm := r_mr (rat_div_le_div_of_nonneg_right
        (r_tr (R.hrhoLo j0) (r_le_add_l (normSq_nonneg (P.col j0)))) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg (β j0 - tJ))
      exact r_tr hm (r_le_sub_of_add_le hwObjLe)
    have hρ2' : (R.ρMin / 2) * ratSq (β j0 - tJ) ≤
        (P.unifiedObj β s - P.unifiedObj βN sN) + R.E_step_blk := by
      have h1 := r_al (c := P.unifiedObj β s - P.unifiedObj βN sN) hlipN'
      rw [r_sub_add] at h1; exact r_tr hρ2 h1
    have hmul := r_ml hρ2' (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos)
    rw [r_four_div_half_mul R.hρMinPos, Rat.mul_add] at hmul
    have h4V := r_mn (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos) hVirtNN
    have h12 := r_tr htri (r_add_le (r_ml hsqE (by decide)) hmul)
    rw [show 2 * ratSq R.ε_blk + ((4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj βN sN) +
      (4 / R.ρMin) * R.E_step_blk) = (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj βN sN) +
      ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) by ac_rfl] at h12
    exact r_tr h12 (r_le_add_r h4V)
  · intro β0 βFinal w βstar sStar hPre hPost hMatch hstarBox hsStar D_cyc Δ2 sz
    have hβgDist : normSq (vecSub βFinal β) ≤ D_cyc := sgl_beta_dist_le gF hPre hPost
    have hOutG : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → β' j = βFinal j :=
      fun j h0 h1 => (hMatch j h0 h1).1.symm
    have hwJ0 : w j0 = tJ := by
      have h1 := (hMatch j0 (hg0 ▸ Nat.le_refl _) (hg1 ▸ Nat.lt_succ_self _)).2
      unfold setCoord at h1; simp only [↓reduceIte] at h1; exact h1
    have hstarNorm : (βstar j0).abs ≤ sStar gF := by
      have ⟨h0, hsq⟩ := hsStar gF
      have hsq' : ratSq (βstar j0) ≤ ratSq (sStar gF) := by
        change rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j)) ≤ ratSq (sStar gF) at hsq
        rwa [hsing (fun j => ratSq (βstar j))] at hsq
      exact rat_abs_le_of_sq_le h0 hsq'
    have hQuad := sgl_singleton_quad_excess gF hkind hsing hcurv rfl hwJ0 hstarBox hstarNorm
    have hsub := P.sgl_block_subgrad_lower gF R.hρMinPos R.hrhoLo R.hLip
      (show 0 ≤ P.colSq j0 from normSq_nonneg _) hOutG hβgDist hQuad
    have hcolLeL : P.colSq j0 ≤ R.L_max := by
      rw [← hsing (fun j => P.colSq j)]; exact hcolLeLmax
    exact sgl_subgrad_widen R gF (normSq_nonneg _) hcolLeL
      (normSq_nonneg _) (normSq_nonneg _)
      (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
      (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _) hVirtNN hsub

/-! ## 2. Zero-`X_g` (`Lg = 0`) & General Main-Path SGL Assembly (`Tier2GroupStepOk`) -/

/-- Zero-`X_g` (`Lg = 0`) pure assembly delivering `|optClamp 0| ≤ R.M_β` AND `Tier2GroupStepOk`
using an opaque rational sqrt bracket (zero `ratSqrtBracket ... 100` unfolding!). -/
public theorem sgl_zeroX_assemble_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hLg0 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) ≤ 0)
    {β : RVec P.p} {s : Fin P.effNg → Rat}
    (hHead : Tier2Headroom R (P.g1 gF - P.g0 gF) 1 β s) :
    let wBlk : RVec P.p := P.setBlock gF β (optZeroClamp P)
    (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
      (optClamp (P.lo c) (P.hi c) 0).abs ≤ R.M_β) ∧
    (∀ β' : RVec P.p,
      (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) → β' c = β c) →
      (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
        β' c = optClamp (P.lo c) (P.hi c) 0) →
      P.BoxFeas β' ∧
      ∃ sw_g : Rat,
        let s' : Fin P.effNg → Rat := fun g' => if g' = gF then sw_g else s g'
        P.NormBounds β' s' ∧
        (∀ g' : Fin P.effNg, g' ≠ gF → s' g' = s g') ∧
        (0 ≤ sw_g ∧ P.blockNormSq gF wBlk ≤ ratSq sw_g) ∧
        (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
          (wBlk c).abs ≤ R.M_β ∧ loSat (P.lo c) (wBlk c) ∧ hiSat (P.hi c) (wBlk c) ∧
          (β' c - wBlk c).abs ≤ R.ε_blk) ∧
        (P.gKind gF = .groupSgl →
          s' gF - sw_g ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j => (β' j - wBlk j).abs)) ∧
        P.unifiedObj β' s' ≤
          P.unifiedObj β s + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk +
          2 * R.M_w * (R.T0_sgl / pow2Nat 100) ∧
        P.blockNormSq gF (vecSub β' β) ≤
          (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj β' s') +
          ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) +
          (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ∧
        ∀ (β0 βFinal w : RVec P.p) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
          (∀ c : Fin P.p, c.val < P.g0 gF → β c = βFinal c) →
          (∀ c : Fin P.p, P.g0 gF ≤ c.val → β c = β0 c) →
          (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
            βFinal c = β' c ∧ w c = wBlk c) →
          P.BoxFeas βstar → P.NormBounds βstar sStar →
          let D_cyc := normSq (vecSub βFinal β0)
          let Δ2 := normSq (vecSub βFinal w)
          let sz : Rat := ((P.g1 gF - P.g0 gF : Nat) : Rat)
          P.blockPen gF βstar (sStar gF) - P.blockPen gF w sw_g -
            rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr w j * (βstar j - w j)) ≥
            -(1 / (2 * R.ρMin)) *
              (4 * sz * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
               4 * ratSq R.L_max *
                 (P.blockNormSq gF (vecSub β' β) + 2 * P.blockNormSq gF (vecSub βFinal w))) -
              2 * R.M_w * (R.T0_sgl / pow2Nat 100)) := by
  intro wBlk
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β := fun c => tier2Headroom_abs_le hHead c
  have hclBd : ∀ c : Fin P.p, (optClamp (P.lo c) (P.hi c) 0).abs ≤ R.M_β := fun c => by
    have h1 := optClamp_zero_abs_le (P.hbox c) (u := β c)
    rw [optClamp_eq_self (hHead.1 c).1 (hHead.1 c).2] at h1; exact Rat.le_trans h1 (hβBd c)
  have hX0 : ∀ (i : Fin P.n) (j : Fin P.p), P.g0 gF ≤ j.val → j.val < P.g1 gF → P.X i j = 0 := by
    intro i j hj0 hj1
    have hcolLe : P.colSq j ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun k => P.colSq k) := by
      unfold rangeSum
      have h1 := finSum_le_of_nonneg_single (f := fun k : Fin P.p =>
          if P.g0 gF ≤ k.val ∧ k.val < P.g1 gF then P.colSq k else 0)
        (fun k => by split; exact normSq_nonneg _; decide) j
      simp only [hj0, hj1, and_self, ↓reduceIte] at h1; exact h1
    have hsq0 : ratSq (P.X i j) ≤ 0 := by
      have h1 := finSum_le_of_nonneg_single (f := fun r : Fin P.n => ratSq (P.X r j))
        (fun r => ratSq_nonneg _) i
      exact r_tr h1 (r_tr hcolLe hLg0)
    exact r_eq_zero_of_sq_le_zero hsq0
  have hL1LeT0 : P.blockL1 gF wBlk ≤ R.T0_sgl := by
    have h1 : P.blockL1 gF wBlk ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.M_β := by
      unfold UnifiedProb.blockL1; rw [← P.rangeSum_const_eq_size gF]
      refine rangeSum_le fun j h0 h1 => ?_
      dsimp only [wBlk]; unfold UnifiedProb.setBlock optZeroClamp
      simp only [h0, h1, and_self, ↓reduceIte]; exact hclBd j
    have hszP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
      Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)
    have h2 := r_mr hszP R.hMβ
    have h3 : (P.p : Rat) * R.M_β ≤ (P.p : Rat) * (R.M_z / R.ρMin + R.M_β) :=
      r_ml (r_le_add_l (rat_div_nonneg R.M_z_nonneg R.hρMinPos)) r_nn
    unfold Tier2BlockRegime.T0_sgl
    exact r_tr h1 (r_tr h2 (r_tr h3 (r_le_add_r (by decide))))
  have hSlackLe : P.gWeight gF * (P.blockL1 gF wBlk / pow2Nat 100) ≤
      2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
    have h1 := rat_mul_le_mul_nn (P.hgWeight gF)
      (rat_div_nonneg (rangeSum_nonneg fun j _ _ => rat_abs_nonneg _) (pow2Nat_pos 100))
      (R.hgwHi gF) (rat_div_le_div_of_nonneg_right hL1LeT0 (pow2Nat_pos 100))
    have h2 := r_mn R.hMw (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100))
    have h3 : R.M_w * (R.T0_sgl / pow2Nat 100) ≤ 2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
      rw [r_two_mul R.M_w, Rat.add_mul]; exact r_le_add_r h2
    exact r_tr h1 h3
  -- Generalize `k := 100` so `ratSqrtBracket ... 100` NEVER unfolds!
  have hzxGen : ∀ (k : Nat), ∃ sw_g : Rat,
      0 ≤ sw_g ∧ P.blockNormSq gF wBlk ≤ ratSq sw_g ∧
      ∀ (y : RVec P.p) (sy : Rat), P.BoxFeas y → 0 ≤ sy → P.blockNormSq gF y ≤ ratSq sy →
        P.blockPen gF y sy - P.blockPen gF wBlk sw_g -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (y j - wBlk j)) ≥
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (y j - wBlk j)) -
            P.gWeight gF * (P.blockL1 gF wBlk / pow2Nat k) := fun k => by
    refine ⟨(UnifiedProb.ratSqrtBracket (P.blockNormSq gF wBlk) (P.blockL1 gF wBlk) k).2, ?_⟩
    have hbr := UnifiedProb.ratSqrtBracket_inv (rangeSum_nonneg fun j _ _ => ratSq_nonneg _)
      (rangeSum_nonneg fun j _ _ => rat_abs_nonneg _) (P.blockNormSq_le_blockL1_sq gF wBlk) k
    rcases hbr with ⟨hlo0, hlohi, _, _, _, hhiSq⟩
    exact ⟨Rat.le_trans hlo0 hlohi, hhiSq, fun y sy hyBox hsy0 hsy =>
      (P.sgl_zeroX_quadratic_excess gF hkind hX0 β k hyBox hsy0 hsy).2.2⟩
  obtain ⟨sw_g, hsw0, hswSq, hzxAll⟩ := hzxGen 100
  refine ⟨fun c _ _ => hclBd c, fun β' hOut hIn => ?_⟩
  have hβ'Eq : β' = wBlk := funext fun c => by
    dsimp only [wBlk]; unfold UnifiedProb.setBlock optZeroClamp
    by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
    · simp only [hr, and_self, ↓reduceIte]; exact hIn c hr.1 hr.2
    · simp only [hr, ↓reduceIte]; exact hOut c hr
  have hBox' : P.BoxFeas β' := fun c => by
    rw [hβ'Eq]; dsimp only [wBlk]; unfold UnifiedProb.setBlock optZeroClamp
    by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
    · simp only [hr, and_self, ↓reduceIte]; exact optClamp_sat (P.hbox c) 0
    · simp only [hr, ↓reduceIte]; exact hHead.1 c
  refine ⟨hBox', sw_g, ?_⟩
  let s' : Fin P.effNg → Rat := fun g' => if g' = gF then sw_g else s g'
  have hNorm' : P.NormBounds β' s' := fun g' => by
    rw [hβ'Eq]
    by_cases hgg : g' = gF
    · subst hgg; dsimp only [s']; simp only [↓reduceIte]; exact ⟨hsw0, hswSq⟩
    · dsimp only [s']; simp only [hgg, ↓reduceIte]
      have hcongr : rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (wBlk j)) =
          rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β j)) :=
        rangeSum_congr fun k hk0 hk1 => by
          dsimp only [wBlk]; unfold UnifiedProb.setBlock
          simp only [sgl_disj_block hgg hk0 hk1, ↓reduceIte]
      change 0 ≤ s g' ∧ rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (wBlk j)) ≤ ratSq (s g')
      rw [hcongr]; exact hHead.2.1 g'
  have hobjDiff : P.unifiedObj β s - P.unifiedObj wBlk s' ≥
      (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) - 2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
    have hexp := P.unifiedObj_sub_expansion β wBlk s s'
    have hmatNN : 0 ≤ (1 / 2) * normSq (vecSub (P.matVec β) (P.matVec wBlk)) :=
      r_mn (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
    have hsum1 : finSum (fun g' : Fin P.effNg =>
          P.blockPen g' β (s g') - P.blockPen g' wBlk (s' g') -
            rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr wBlk j * (β j - wBlk j))) =
        P.blockPen gF β (s gF) - P.blockPen gF wBlk sw_g -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr wBlk j * (β j - wBlk j)) := by
      have hc : finSum (fun g' : Fin P.effNg =>
            P.blockPen g' β (s g') - P.blockPen g' wBlk (s' g') -
              rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr wBlk j * (β j - wBlk j))) =
          finSum (fun g' : Fin P.effNg =>
            if g' = gF then P.blockPen gF β (s gF) - P.blockPen gF wBlk sw_g -
              rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr wBlk j * (β j - wBlk j)) else 0) :=
        finSum_congr fun g' => by
          by_cases hgg : g' = gF
          · subst hgg; dsimp only [s']; simp only [↓reduceIte]
          · simp only [hgg, ↓reduceIte]
            have heq : ∀ k : Fin P.p, P.g0 g' ≤ k.val → k.val < P.g1 g' → β k = wBlk k :=
              fun k hk0 hk1 => by
                dsimp only [wBlk]; unfold UnifiedProb.setBlock
                simp only [sgl_disj_block hgg hk0 hk1, ↓reduceIte]
            rw [P.blockPen_congr g' heq]
            have hs'g : s' g' = s g' := by dsimp only [s']; simp only [hgg, ↓reduceIte]
            rw [hs'g]
            have hc0 :
                rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr wBlk j * (β j - wBlk j)) = 0 := by
              unfold rangeSum
              rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
                by_cases hr : P.g0 g' ≤ k.val ∧ k.val < P.g1 g'
                · simp only [hr, and_self, ↓reduceIte, heq k hr.1 hr.2, Rat.sub_self, Rat.mul_zero]
                · simp only [hr, ↓reduceIte]), finSum_zero]
            rw [hc0, Rat.sub_self, r_sub_zero]
      rw [hc, finSum_ite_eq]
    have hcorr0 : ∀ (v : RVec P.p) (j : Fin P.p), P.g0 gF ≤ j.val → j.val < P.g1 gF →
        P.corr v j = 0 := fun v j h0 h1 => by
      unfold UnifiedProb.corr dot UnifiedProb.col
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by rw [hX0 i j h0 h1, Rat.zero_mul]),
        finSum_zero]
    have hcorrEq : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr wBlk j * (β j - wBlk j)) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (β j - wBlk j)) :=
      rangeSum_congr fun j h0 h1 => by rw [hcorr0 wBlk j h0 h1, hcorr0 β j h0 h1]
    have hρSum : (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (β j - wBlk j)) := by
      unfold UnifiedProb.blockNormSq vecSub rangeSum; rw [← finSum_mul_left]
      refine finSum_le fun j => ?_
      by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]
        rw [r_sq_sub_comm]
        exact r_mr (rat_div_le_div_of_nonneg_right (R.hrhoLo j) (by decide : (0 : Rat) < 2))
          (ratSq_nonneg _)
      · simp only [hr, ↓reduceIte, Rat.mul_zero]; exact Rat.le_refl
    have hzxBeta := hzxAll β (s gF) hHead.1 (hHead.2.1 gF).1 (hHead.2.1 gF).2
    rw [hexp, hsum1, hcorrEq]
    exact r_tr (r_sub_le hρSum hSlackLe) (r_tr hzxBeta (r_le_add_l hmatNN))
  have hEstepNN : 0 ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk :=
    r_mn r_nn R.E_step_blk_nonneg
  refine ⟨hNorm', fun g' hne => by dsimp only [s']; simp only [hne, ↓reduceIte], ⟨hsw0, hswSq⟩,
    fun c hc0 hc1 => by
      dsimp only [wBlk]; unfold UnifiedProb.setBlock optZeroClamp
      simp only [hc0, hc1, and_self, ↓reduceIte]
      refine ⟨hclBd c, (optClamp_sat (P.hbox c) 0).1, (optClamp_sat (P.hbox c) 0).2, ?_⟩
      rw [hIn c hc0 hc1, Rat.sub_self, r_abs_zero]; exact R.ε_blk_nonneg,
    fun _ => by
      dsimp only [s']; simp only [↓reduceIte, Rat.sub_self]
      exact rangeSum_nonneg fun j _ _ => rat_abs_nonneg _,
    ?_, ?_, ?_⟩
  · rw [hβ'Eq]
    have hnn : 0 ≤ (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) :=
      r_mn (rat_div_nonneg (Rat.le_of_lt R.hρMinPos) (by decide : (0 : Rat) < 2))
        (rangeSum_nonneg fun j _ _ => ratSq_nonneg _)
    have hle := r_le_add_of_sub_ge_neg hobjDiff hnn
    exact r_tr hle (r_ar (r_le_add_r hEstepNN))
  · rw [hβ'Eq]
    have hmul := r_ml (Rat.sub_right_le_iff_le_add.mp hobjDiff)
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos)
    rw [r_four_div_half_mul R.hρMinPos, Rat.mul_add] at hmul
    have hnn1 : 0 ≤ P.blockNormSq gF (vecSub wBlk β) := rangeSum_nonneg fun j _ _ => ratSq_nonneg _
    have h1 : P.blockNormSq gF (vecSub wBlk β) ≤ 2 * P.blockNormSq gF (vecSub wBlk β) := by
      rw [r_two_mul]; exact r_le_add_r hnn1
    have hnn2 : 0 ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) :=
      r_mn r_nn (r_an (r_mn (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos)
        R.E_step_blk_nonneg) (r_mn (by decide) (ratSq_nonneg R.ε_blk)))
    exact r_tr (r_tr h1 hmul) (r_ar (r_le_add_r hnn2))
  · intro β0 βFinal w βstar sStar hPre hPost hMatch hstarBox hsStar D_cyc Δ2 sz
    have hβgDist : normSq (vecSub βFinal β) ≤ D_cyc := sgl_beta_dist_le gF hPre hPost
    have hOutG : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → β' j = βFinal j :=
      fun j h0 h1 => (hMatch j h0 h1).1.symm
    have hzxStar := hzxAll βstar (sStar gF) hstarBox (hsStar gF).1 (hsStar gF).2
    have hcw : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → w j = wBlk j :=
      fun j h0 h1 => (hMatch j h0 h1).2
    have hcongrPen : P.blockPen gF w sw_g = P.blockPen gF wBlk sw_g := P.blockPen_congr gF hcw
    have hcongrCorr : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - w j)) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - wBlk j)) :=
      rangeSum_congr fun j h0 h1 => by rw [hcw j h0 h1]
    have hcongrRho : rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - wBlk j)) :=
      rangeSum_congr fun j h0 h1 => by rw [hcw j h0 h1]
    have hQuad :
        ((0 : Rat) / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - β j)) -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - β j)) +
        P.blockPen gF βstar (sStar gF) -
        (((0 : Rat) / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (w j - β j)) -
         rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (w j - β j)) +
         P.blockPen gF w sw_g) ≥
        ((0 : Rat) / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - w j)) +
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) -
        2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
      have h0d : (0 : Rat) / 2 = 0 := by rw [Rat.div_def, Rat.zero_mul]
      have hdiffC : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - β j)) -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (w j - β j)) =
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - w j)) := by
        unfold rangeSum; rw [← finSum_sub]
        refine finSum_congr fun j => ?_
        by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
        · simp only [hr, and_self, ↓reduceIte]; rw [← r_mul_sub, r_sub_sub_cancel_r]
        · simp only [hr, ↓reduceIte, Rat.sub_self]
      rw [h0d, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul, Rat.zero_add,
        r_zero_sub, r_zero_sub, hcongrPen, hcongrRho]
      have hlhs : (-rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - β j)) +
            P.blockPen gF βstar (sStar gF)) -
          (-rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (w j - β j)) +
            P.blockPen gF wBlk sw_g) =
          P.blockPen gF βstar (sStar gF) - P.blockPen gF wBlk sw_g -
            rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - wBlk j)) := by
        rw [← hcongrCorr, ← hdiffC]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
      rw [hlhs]; exact r_tr (r_sub_le Rat.le_refl hSlackLe) hzxStar
    have hsub := P.sgl_block_subgrad_lower gF R.hρMinPos R.hrhoLo R.hLip (by decide : (0 : Rat) ≤ 0)
      hOutG hβgDist hQuad
    exact sgl_subgrad_widen R gF (by decide) (Rat.le_of_lt R.hLmaxPos)
      (normSq_nonneg _) (normSq_nonneg _)
      (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
      (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _) Rat.le_refl hsub

/-- Main-path (`0 < Lg ≤ R.L_max`, `0 < gw`) pure assembly taking an opaque exact rational
bisection bracket `(aEx, bEx)`: proves `∀ c ∈ gF, |nbVec c| ≤ R.M_β` BEFORE Loop 2 AND delivers
every postcondition of `Tier2GroupStepOk`! -/
public theorem sgl_main_assemble_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    {Lg aEx bEx : Rat} (hLgNN : 0 ≤ Lg)
    (hLgGe : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) ≤ Lg)
    (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} {s : Fin P.effNg → Rat}
    (hHead : Tier2Headroom R (P.g1 gF - P.g0 gF) 1 β s)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (hbOk : P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    {nbVec : RVec P.p}
    (hnbBox : ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
      loSat (P.lo c) (nbVec c) ∧ hiSat (P.hi c) (nbVec c))
    (hnbErr : ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
      (nbVec c - P.sglProxCoord gF Lg β c bEx).abs ≤ R.ε_sgl) :
    let wBlk : RVec P.p := P.setBlock gF β (fun j => P.sglProxCoord gF Lg β j bEx)
    let β' : RVec P.p := P.setBlock gF β nbVec
    let s' : Fin P.effNg → Rat := fun g' =>
      if g' = gF then bEx + P.blockL1 gF (vecSub β' wBlk) else s g'
    (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF → (nbVec c).abs ≤ R.M_β) ∧
    P.BoxFeas β' ∧ P.NormBounds β' s' ∧
    (∀ g' : Fin P.effNg, g' ≠ gF → s' g' = s g') ∧
    (0 ≤ bEx ∧ P.blockNormSq gF wBlk ≤ ratSq bEx) ∧
    (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
      (wBlk c).abs ≤ R.M_β ∧ loSat (P.lo c) (wBlk c) ∧ hiSat (P.hi c) (wBlk c) ∧
      (β' c - wBlk c).abs ≤ R.ε_blk) ∧
    (P.gKind gF = .groupSgl →
      s' gF - bEx ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j => (β' j - wBlk j).abs)) ∧
    P.unifiedObj β' s' ≤
      P.unifiedObj β s + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk +
      2 * R.M_w * (R.T0_sgl / pow2Nat 100) ∧
    P.blockNormSq gF (vecSub β' β) ≤
      (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj β' s') +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) +
      (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ∧
    ∀ (β0 βFinal w : RVec P.p) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
      (∀ c : Fin P.p, c.val < P.g0 gF → β c = βFinal c) →
      (∀ c : Fin P.p, P.g0 gF ≤ c.val → β c = β0 c) →
      (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
        βFinal c = β' c ∧ w c = wBlk c) →
      P.BoxFeas βstar → P.NormBounds βstar sStar →
      let D_cyc := normSq (vecSub βFinal β0)
      let Δ2 := normSq (vecSub βFinal w)
      let sz : Rat := ((P.g1 gF - P.g0 gF : Nat) : Rat)
      P.blockPen gF βstar (sStar gF) - P.blockPen gF w bEx -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr w j * (βstar j - w j)) ≥
        -(1 / (2 * R.ρMin)) *
          (4 * sz * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
           4 * ratSq R.L_max *
             (P.blockNormSq gF (vecSub β' β) + 2 * P.blockNormSq gF (vecSub βFinal w))) -
          2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
  intro wBlk β' s'
  have hbPos : 0 < bEx := r_le_lt ha0 hab
  have hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j := fun j =>
    r_lt_le R.hρMinPos (r_tr (R.hrhoLo j) (r_le_add_l hLgNN))
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hwNormEq : P.blockNormSq gF wBlk = P.sglProxNormSq gF Lg β bEx :=
    rangeSum_congr fun j h0 h1 => by
      dsimp only [wBlk]; unfold UnifiedProb.setBlock; simp only [h0, h1, and_self, ↓reduceIte]
  have hwNormLe : P.blockNormSq gF wBlk ≤ ratSq bEx := hwNormEq.symm ▸ hbOk
  let sw : Fin P.effNg → Rat := fun g' => if g' = gF then bEx else s g'
  have hwNormB : P.NormBounds wBlk sw := fun g' => by
    by_cases hgg : g' = gF
    · subst hgg; dsimp only [sw]; simp only [↓reduceIte]; exact ⟨Rat.le_of_lt hbPos, hwNormLe⟩
    · dsimp only [sw]; simp only [hgg, ↓reduceIte]
      have hc : rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (wBlk j)) =
          rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β j)) :=
        rangeSum_congr fun k hk0 hk1 => by
          dsimp only [wBlk]; unfold UnifiedProb.setBlock
          simp only [sgl_disj_block hgg hk0 hk1, ↓reduceIte]
      change 0 ≤ s g' ∧ rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (wBlk j)) ≤ ratSq (s g')
      rw [hc]; exact hHead.2.1 g'
  have hβ'NormB : P.NormBounds β' s' := fun g' => by
    by_cases hgg : g' = gF
    · subst hgg; dsimp only [s']; simp only [↓reduceIte]
      have hL1nn : 0 ≤ P.blockL1 g' (vecSub β' wBlk) :=
        rangeSum_nonneg fun j _ _ => rat_abs_nonneg _
      refine ⟨r_an (Rat.le_of_lt hbPos) hL1nn, ?_⟩
      exact rat_minkowski_rangeSum hg01 hg1p (Rat.le_of_lt hbPos) hL1nn hwNormLe
        (P.blockNormSq_le_blockL1_sq g' (vecSub β' wBlk))
        fun j _ _ => by
          have htri := rat_abs_add_le (wBlk j) (β' j - wBlk j)
          rwa [Rat.add_comm (wBlk j), Rat.sub_add_cancel] at htri
    · dsimp only [s']; simp only [hgg, ↓reduceIte]
      have hc : rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β' j)) =
          rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β j)) :=
        rangeSum_congr fun k hk0 hk1 => by
          dsimp only [β']; unfold UnifiedProb.setBlock
          simp only [sgl_disj_block hgg hk0 hk1, ↓reduceIte]
      change 0 ≤ s g' ∧ rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β' j)) ≤ ratSq (s g')
      rw [hc]; exact hHead.2.1 g'
  have hBox' : P.BoxFeas β' := fun c => by
    dsimp only [β']; unfold UnifiedProb.setBlock
    by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
    · simp only [hr, and_self, ↓reduceIte]; exact hnbBox c hr.1 hr.2
    · simp only [hr, ↓reduceIte]; exact hHead.1 c
  have hVirtLe : 2 * P.gWeight gF * (bEx - aEx) ≤ 2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
    rw [hdiff]
    exact r_mr (r_ml (R.hgwHi gF) (by decide : (0 : Rat) ≤ 2))
      (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100))
  have hwDesc : P.unifiedObj β s - P.unifiedObj wBlk sw ≥
      (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) - 2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
    have hexp := P.unifiedObj_sub_expansion wBlk β sw s
    have hmaj := P.sgl_majorization_quad gF hLgGe (γ := wBlk) (β := β)
      (fun j hnot => by
        dsimp only [wBlk]; unfold UnifiedProb.setBlock; simp only [hnot, ↓reduceIte])
    have hsum1 : finSum (fun g' : Fin P.effNg =>
          P.blockPen g' wBlk (sw g') - P.blockPen g' β (s g') -
            rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr β j * (wBlk j - β j))) =
        P.blockPen gF wBlk bEx - P.blockPen gF β (s gF) -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (wBlk j - β j)) := by
      have hc : finSum (fun g' : Fin P.effNg =>
            P.blockPen g' wBlk (sw g') - P.blockPen g' β (s g') -
              rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr β j * (wBlk j - β j))) =
          finSum (fun g' : Fin P.effNg =>
            if g' = gF then P.blockPen gF wBlk bEx - P.blockPen gF β (s gF) -
              rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (wBlk j - β j)) else 0) :=
        finSum_congr fun g' => by
          by_cases hgg : g' = gF
          · subst hgg; dsimp only [sw]; simp only [↓reduceIte]
          · simp only [hgg, ↓reduceIte]
            have heq : ∀ k : Fin P.p, P.g0 g' ≤ k.val → k.val < P.g1 g' → wBlk k = β k :=
              fun k hk0 hk1 => by
                dsimp only [wBlk]; unfold UnifiedProb.setBlock
                simp only [sgl_disj_block hgg hk0 hk1, ↓reduceIte]
            rw [P.blockPen_congr g' heq]; dsimp only [sw]; simp only [hgg, ↓reduceIte]
            have hc0 : rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr β j * (wBlk j - β j)) = 0 := by
              unfold rangeSum
              rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
                by_cases hr : P.g0 g' ≤ k.val ∧ k.val < P.g1 g'
                · simp only [hr, and_self, ↓reduceIte, heq k hr.1 hr.2, Rat.sub_self, Rat.mul_zero]
                · simp only [hr, ↓reduceIte]), finSum_zero]
            rw [hc0, Rat.sub_self, r_sub_zero]
      rw [hc, finSum_ite_eq]
    have hqEx :
        (Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - β j)) -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (β j - β j)) +
        P.blockPen gF β (s gF) -
        ((Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (wBlk j - β j)) -
         rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (wBlk j - β j)) +
         P.blockPen gF wBlk bEx) ≥
        (Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - wBlk j)) +
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (β j - wBlk j)) -
        2 * P.gWeight gF * (bEx - aEx) :=
      P.sgl_virtual_target_quadratic_excess gF hkind hLgNN hApos ha0 hab β hbOk haOk
        hHead.1 (hHead.2.1 gF).1 (hHead.2.1 gF).2
    have h0sub : rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - β j)) = 0 := by
      unfold rangeSum
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
        by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
        · simp only [hr, and_self, ↓reduceIte, Rat.sub_self, r_sq_zero]
        · simp only [hr, ↓reduceIte]), finSum_zero]
    have h0corr : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (β j - β j)) = 0 := by
      unfold rangeSum
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
        by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
        · simp only [hr, and_self, ↓reduceIte, Rat.sub_self, Rat.mul_zero]
        · simp only [hr, ↓reduceIte]), finSum_zero]
    have hLgNN2 : 0 ≤ (Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - wBlk j)) :=
      r_mn (rat_div_nonneg hLgNN (by decide : (0 : Rat) < 2))
        (rangeSum_nonneg fun j _ _ => ratSq_nonneg _)
    have hρSum : (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (β j - wBlk j)) := by
      unfold UnifiedProb.blockNormSq vecSub rangeSum; rw [← finSum_mul_left]
      refine finSum_le fun j => ?_
      by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]
        rw [r_sq_sub_comm]
        exact r_mr (rat_div_le_div_of_nonneg_right (R.hrhoLo j) (by decide : (0 : Rat) < 2))
          (ratSq_nonneg _)
      · simp only [hr, ↓reduceIte, Rat.mul_zero]; exact Rat.le_refl
    have hmaj2 := r_ml hmaj
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
    rw [hsum1] at hexp
    rw [h0sub, h0corr, Rat.mul_zero, r_sub_zero, Rat.zero_add] at hqEx
    have hbnEq : P.blockNormSq gF (vecSub wBlk β) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (wBlk j - β j)) := rfl
    rw [hbnEq] at hmaj2 hρSum ⊢
    have hhalf : (1 / 2) * (Lg * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (wBlk j - β j))) =
        (Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (wBlk j - β j)) := by
      rw [Rat.div_def 1, Rat.one_mul, Rat.div_def Lg]; ac_rfl
    rw [hhalf] at hmaj2
    have hup : P.unifiedObj wBlk sw - P.unifiedObj β s ≤
        (Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (wBlk j - β j)) +
        (P.blockPen gF wBlk bEx - P.blockPen gF β (s gF) -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (wBlk j - β j))) := by
      rw [hexp]; exact r_ar hmaj2
    have hdown := Rat.neg_le_neg hup
    rw [r_neg_sub] at hdown
    have hnegEq : -((Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (wBlk j - β j)) +
        (P.blockPen gF wBlk bEx - P.blockPen gF β (s gF) -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (wBlk j - β j)))) =
        P.blockPen gF β (s gF) -
        ((Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (wBlk j - β j)) -
         rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (wBlk j - β j)) +
         P.blockPen gF wBlk bEx) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    rw [hnegEq] at hdown
    exact r_tr (r_sub_le (r_tr hρSum (r_le_add_l hLgNN2)) hVirtLe) (r_tr hqEx hdown)
  have hnnW : 0 ≤ (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) :=
    r_mn (rat_div_nonneg (Rat.le_of_lt R.hρMinPos) (by decide : (0 : Rat) < 2))
      (rangeSum_nonneg fun j _ _ => ratSq_nonneg _)
  have hwObjLe : P.unifiedObj wBlk sw ≤ P.unifiedObj β s + 2 * R.M_w * (R.T0_sgl / pow2Nat 100) :=
    r_le_add_of_sub_ge_neg hwDesc hnnW
  have hHead1 : P.unifiedObj β s + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk +
      2 * R.M_w * (R.T0_sgl / pow2Nat 100) ≤ (R.ρMin / 2) * ratSq R.M_β := by
    have h1 := hHead.2.2; have hcast1 : ((1 : Nat) : Rat) = 1 := rfl
    rwa [hcast1, Rat.one_mul] at h1
  have hwBd : ∀ c : Fin P.p, (wBlk c).abs ≤ R.M_β := by
    have hEstep := r_mn (r_nn (n := P.g1 gF - P.g0 gF)) R.E_step_blk_nonneg
    have hwObjBd : P.unifiedObj wBlk sw ≤ (R.ρMin / 2) * ratSq R.M_β :=
      r_tr hwObjLe (r_tr (r_ar (r_le_add_r hEstep)) hHead1)
    exact P.abs_le_of_unifiedObj_le R.hρMinPos R.hrhoLo R.hMβ hwNormB hwObjBd
  have hlip := P.sgl_block_obj_lipschitz_excess gF R.hMX R.hMy R.hMβ R.hMlam R.hMρ R.hMw
    R.ε_blk_nonneg R.hX R.hy R.hlam R.hrhoHi (R.hgwHi gF) (Rat.le_trans hLgGe hLgLe)
    (γ := β') (w := wBlk) (sγ := s') (sw := sw)
    (fun j hnot => by
      dsimp only [β', wBlk]; unfold UnifiedProb.setBlock; simp only [hnot, ↓reduceIte])
    (fun g' hne => by dsimp only [s', sw]; simp only [hne, ↓reduceIte])
    hwBd
    (fun j => by
      dsimp only [β', wBlk]; unfold UnifiedProb.setBlock
      by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]; exact hnbErr j hr.1 hr.2
      · simp only [hr, ↓reduceIte, Rat.sub_self, r_abs_zero]; exact R.ε_blk_nonneg)
    (fun _ => by
      dsimp only [s', sw]; simp only [↓reduceIte]; rw [Rat.add_comm, r_add_sub_cancel]
      exact Rat.le_refl)
  have hlip' : P.unifiedObj β' s' - P.unifiedObj wBlk sw ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk := by
    dsimp only at hlip
    have heq : ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk =
        (((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.L_max + R.M_ρ + (P.p : Rat) * R.M_w) / 2) *
          ratSq R.ε_blk + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.G_1 * R.ε_blk := by
      unfold Tier2BlockRegime.E_step_blk
      rw [Rat.mul_add, Rat.div_def (R.L_max + R.M_ρ + (P.p : Rat) * R.M_w), Rat.div_def,
        show ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          ((R.L_max + R.M_ρ + (P.p : Rat) * R.M_w) * 2⁻¹ * ratSq R.ε_blk) =
          ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.L_max + R.M_ρ + (P.p : Rat) * R.M_w) *
          2⁻¹ * ratSq R.ε_blk by ac_rfl, ← Rat.mul_assoc]
    unfold Tier2BlockRegime.G_1 Tier2BlockRegime.M_r at heq
    rwa [← heq] at hlip
  have hObj'Le : P.unifiedObj β' s' ≤
      P.unifiedObj β s + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk +
      2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
    have h1 := r_tr (Rat.sub_right_le_iff_le_add.mp hlip') (r_al hwObjLe)
    rwa [show ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk +
      (P.unifiedObj β s + 2 * R.M_w * (R.T0_sgl / pow2Nat 100)) =
      P.unifiedObj β s + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk +
      2 * R.M_w * (R.T0_sgl / pow2Nat 100) by ac_rfl] at h1
  have hβ'Bd : ∀ c : Fin P.p, (β' c).abs ≤ R.M_β :=
    P.abs_le_of_unifiedObj_le R.hρMinPos R.hrhoLo R.hMβ hβ'NormB (r_tr hObj'Le hHead1)
  refine ⟨fun c h0 h1 => by
      have h := hβ'Bd c; dsimp only [β'] at h; unfold UnifiedProb.setBlock at h
      simp only [h0, h1, and_self, ↓reduceIte] at h; exact h,
    hBox', hβ'NormB, fun g' hne => by dsimp only [s']; simp only [hne, ↓reduceIte],
    ⟨Rat.le_of_lt hbPos, hwNormLe⟩,
    fun c h0 h1 => by
      refine ⟨hwBd c, ?_, ?_, ?_⟩
      · dsimp only [wBlk]; unfold UnifiedProb.setBlock UnifiedProb.sglProxCoord
        simp only [h0, h1, and_self, ↓reduceIte]; exact (optClamp_sat (P.hbox c) _).1
      · dsimp only [wBlk]; unfold UnifiedProb.setBlock UnifiedProb.sglProxCoord
        simp only [h0, h1, and_self, ↓reduceIte]; exact (optClamp_sat (P.hbox c) _).2
      · dsimp only [β', wBlk]; unfold UnifiedProb.setBlock; simp only [h0, h1, and_self, ↓reduceIte]
        exact hnbErr c h0 h1,
    fun _ => by
      dsimp only [s']; simp only [↓reduceIte]; unfold UnifiedProb.blockL1 vecSub
      rw [Rat.add_comm, r_add_sub_cancel]; exact Rat.le_refl,
    hObj'Le, ?_, ?_⟩
  · have htri : P.blockNormSq gF (vecSub β' β) ≤
        2 * P.blockNormSq gF (vecSub β' wBlk) + 2 * P.blockNormSq gF (vecSub wBlk β) := by
      unfold UnifiedProb.blockNormSq vecSub rangeSum
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      refine finSum_le fun j => ?_
      by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]
        have h := rat_sq_add_le_two_mul (β' j - wBlk j) (wBlk j - β j)
        rwa [r_sub_add] at h
      · simp only [hr, ↓reduceIte, Rat.mul_zero, Rat.add_zero]; exact Rat.le_refl
    have hbwSq : P.blockNormSq gF (vecSub β' wBlk) ≤
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq R.ε_blk := by
      unfold UnifiedProb.blockNormSq vecSub; rw [← P.rangeSum_const_eq_size gF]
      refine rangeSum_le fun j h0 h1 => rat_sq_le_sq_of_abs_le ?_
      rw [rat_abs_of_nn R.ε_blk_nonneg]; dsimp only [β', wBlk]; unfold UnifiedProb.setBlock
      simp only [h0, h1, and_self, ↓reduceIte]; exact hnbErr j h0 h1
    have hdiffStep : P.unifiedObj β s - P.unifiedObj wBlk sw ≤
        (P.unifiedObj β s - P.unifiedObj β' s') +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk := by
      have h1 := r_al (c := P.unifiedObj β s - P.unifiedObj β' s') hlip'
      rwa [r_sub_add] at h1
    have hmul := r_ml (r_tr (Rat.sub_right_le_iff_le_add.mp hwDesc) (r_ar hdiffStep))
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos)
    rw [r_four_div_half_mul R.hρMinPos, Rat.mul_add, Rat.mul_add] at hmul
    have hcomb := r_tr htri (r_add_le (r_ml hbwSq (by decide)) hmul)
    rw [show 2 * (((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq R.ε_blk) +
      ((4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj β' s') +
       (4 / R.ρMin) * (((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk) +
       (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100))) =
      (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj β' s') +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) +
      (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) by
      rw [Rat.mul_add ((P.g1 gF - P.g0 gF : Nat) : Rat)]; ac_rfl] at hcomb
    exact hcomb
  · intro β0 βFinal w βstar sStar hPre hPost hMatch hstarBox hsStar D_cyc Δ2 sz
    have hβgDist : normSq (vecSub βFinal β) ≤ D_cyc := sgl_beta_dist_le gF hPre hPost
    have hOutG : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → β' j = βFinal j :=
      fun j h0 h1 => (hMatch j h0 h1).1.symm
    have hqStar := P.sgl_virtual_target_quadratic_excess gF hkind hLgNN hApos ha0 hab β hbOk haOk
      hstarBox (hsStar gF).1 (hsStar gF).2
    have hcw : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → w j = wBlk j :=
      fun j h0 h1 => (hMatch j h0 h1).2
    have hQuad :
        (Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - β j)) -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - β j)) +
        P.blockPen gF βstar (sStar gF) -
        ((Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (w j - β j)) -
         rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (w j - β j)) +
         P.blockPen gF w bEx) ≥
        (Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - w j)) +
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) -
        2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
      have hc1 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (w j - β j)) =
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (wBlk j - β j)) :=
        rangeSum_congr fun j h0 h1 => by rw [hcw j h0 h1]
      have hc2 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (w j - β j)) =
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (wBlk j - β j)) :=
        rangeSum_congr fun j h0 h1 => by rw [hcw j h0 h1]
      have hc3 : P.blockPen gF w bEx = P.blockPen gF wBlk bEx := P.blockPen_congr gF hcw
      have hc4 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - w j)) =
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - wBlk j)) :=
        rangeSum_congr fun j h0 h1 => by rw [hcw j h0 h1]
      have hc5 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) =
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - wBlk j)) :=
        rangeSum_congr fun j h0 h1 => by rw [hcw j h0 h1]
      rw [hc1, hc2, hc3, hc4, hc5]
      exact r_tr (r_sub_le Rat.le_refl hVirtLe) hqStar
    have hsub := P.sgl_block_subgrad_lower gF R.hρMinPos R.hrhoLo R.hLip hLgNN
      hOutG hβgDist hQuad
    exact sgl_subgrad_widen R gF hLgNN hLgLe
      (normSq_nonneg _) (normSq_nonneg _)
      (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
      (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _) Rat.le_refl hsub

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglAssemble
