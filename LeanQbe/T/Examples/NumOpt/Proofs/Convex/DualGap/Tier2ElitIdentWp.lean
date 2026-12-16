/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2IdentMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2ElitistMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2ElitistRate
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2ElitIdentWp`: Inactive-Zero Identification WP for Elitist Blocks

Verifies `bwen_vsolv_update_group_elitist_ident_wp` matching
`bwenVsolvUpdateGroupElitistIdentSpec` (`<= std3`, zero `maxHeartbeats` overrides):
under `P.unifiedObj β0 sInit - P.unifiedObj β* s* + sz * E_step_blk ≤ T2.ε_ident`,
every inactive Elitist coordinate (`T2.βstar j = 0`) is set to exact `0.0` while preserving
`Tier2Headroom`, `tier2DriftBound`, and `unifiedObj` descent!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2ElitIdentWp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2IdentMath
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 0. Pure Kernel Micro-Helpers (`Rat`, `Nat`, `BitVec`) -/

private theorem r_al {a b : Rat} (c : Rat) (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem r_ar {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem r_aa {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (r_ar c h1) (r_al b h2)

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem r_tri (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have h := rat_abs_add_le (a - b) (b - c)
  have heq : (a - b) + (b - c) = a - c := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.add_assoc (-b) b (-c),
      Rat.neg_add_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
  rwa [heq] at h

private theorem r_add_sub_add (a b c d : Rat) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc a b (-c + -d),
    ← Rat.add_assoc b (-c) (-d), Rat.add_comm b (-c), Rat.add_assoc (-c) b (-d),
    ← Rat.add_assoc a (-c) (b + -d), ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]

private theorem r_u64_add_err (u M E : Rat) : u * (M + E) + E = (1 + u) * E + u * M := by
  rw [Rat.mul_add, Rat.add_assoc, Rat.add_comm (u * M), Rat.add_comm (u * E) E,
    show E + u * E = (1 + u) * E by rw [Rat.add_mul, Rat.one_mul]]

private theorem r_u64_diag_err (u A B C eta : Rat) :
    u * ((A + B) * C) + eta + B * C = (1 + u) * B * C + u * A * C + eta := by
  rw [Rat.add_mul A B C, Rat.mul_add u (A * C) (B * C),
    Rat.add_comm (u * (A * C) + u * (B * C)) eta, Rat.add_assoc eta,
    Rat.add_comm (u * (A * C)) (u * (B * C)), Rat.add_assoc (u * (B * C)) (u * (A * C)) (B * C),
    Rat.add_comm (u * (A * C)) (B * C), ← Rat.add_assoc (u * (B * C)) (B * C) (u * (A * C)),
    Rat.add_comm eta, Rat.add_mul (1 : Rat) u B, Rat.one_mul, Rat.add_mul B (u * B) C,
    Rat.add_comm (B * C) (u * B * C), Rat.mul_assoc u B C, Rat.mul_assoc u A C]

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem bv64_addr_idx4 (base j : BitVec 64) :
    base + j * 4#64 = base + BitVec.ofNat 64 (4 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem store_array64_f64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) :=
  store_array64 v hi h

private theorem eq_of_le_of_not_ult {j g1 : BitVec 64}
    (hjLe : j.toNat ≤ g1.toNat) (hF : decide (j.toNat < g1.toNat) = false) :
    j.toNat = g1.toNat :=
  Nat.le_antisymm hjLe (Nat.not_lt.mp (decide_eq_false_iff_not.mp hF))

private theorem bv64_step_le_ei {j g1 : BitVec 64} {p : Nat}
    (hjLt : j.toNat < g1.toNat) (hg1p : g1.toNat ≤ p) (hpM : p ≤ bwenMaxDim) :
    (j + 1).toNat = j.toNat + 1 ∧ g1.toNat - (j + 1).toNat < g1.toNat - j.toNat ∧
      (j + 1).toNat ≤ g1.toNat := by
  have hj1Lt : j.toNat + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hjLt) (Nat.le_trans hg1p hpM)) (by decide)
  have h1 : (j + 1).toNat = j.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hj1Lt]
  refine ⟨h1, ?_, h1 ▸ Nat.succ_le_of_lt hjLt⟩
  rw [h1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self j.toNat)

public section

/-! ## 1. Pure Coordinate Input Error Lemmas (`cJ`, `lpEff`, `lnEff`) -/

/-- Exact FP error bound `(f64ValRat cJ - (P.corr β jF + P.colSq jF * β jF)).abs ≤ R.δ_c`
(`<= std3`), shared by Elitist and singleton SGL inactive identification! -/
public theorem t2_coord_cJ_err {P : UnifiedProb} (R : Tier2BlockRegime P)
    {cn2Ws betaWs rWs : List (BitVec 64)} (jF : Fin P.p) {kDrift : Nat} (hkDrift : kDrift ≤ P.p)
    (hcn2 : ColNorm2Tier2Ok P cn2Ws)
    (hβFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hβBd : ∀ c : Fin P.p, (f64ValRat (betaWs.getD c.val 0#64)).abs ≤ R.M_β)
    (hrDrift : ∀ i : Fin P.n,
      (f64ValRat (rWs.getD i.val 0#64) -
        P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤ tier2DriftBound R kDrift)
    {dotJ : BitVec 64} (hdotF : f64IsFinite dotJ = true)
    (hdotErr :
      (f64ValRat dotJ - dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
        2 * (P.n : Rat) * u64 * finSum (fun i : Fin P.n =>
          (P.X i jF * f64ValRat (rWs.getD i.val 0#64)).abs) + 2 * (P.n : Rat) * eta64)
    (hlj2bF : f64IsFinite (f64Mul (cn2Ws.getD jF.val 0#64) (betaWs.getD jF.val 0#64)) = true)
    (hcJF : f64IsFinite (f64Add dotJ (f64Mul (cn2Ws.getD jF.val 0#64) (betaWs.getD jF.val 0#64))) =
      true) :
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    (f64ValRat (f64Add dotJ (f64Mul (cn2Ws.getD jF.val 0#64) (betaWs.getD jF.val 0#64))) -
      (P.corr β jF + P.colSq jF * β jF)).abs ≤ R.δ_c := by
  intro β
  let lj2 := cn2Ws.getD jF.val 0#64
  let oldB := betaWs.getD jF.val 0#64
  let lj2b := f64Mul lj2 oldB
  let cJ := f64Add dotJ lj2b
  have huNN : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
  have hcolLe : P.colSq jF ≤ (P.n : Rat) * ratSq R.M_X := by
    unfold UnifiedProb.colSq normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn R.hMX]; exact R.hX i jF)
  have hdotPre := tier2_dot_precond_corr R (j := jF) hkDrift hβBd hrDrift
  have hdotCorr : (f64ValRat dotJ - P.corr β jF).abs ≤ R.δ_dot + R.δ_drift :=
    Rat.le_trans (r_tri _ (dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64))) _)
      (r_aa (Rat.le_trans hdotErr hdotPre.2.2.2) hdotPre.2.2.1)
  have hcn2j := hcn2.2 jF
  have hlj2F : f64IsFinite lj2 = true := hcn2j.1
  have hlj2Err : (f64ValRat lj2 - P.colSq jF).abs ≤ R.δ_col := by
    have h1 := hcn2j.2.2
    have h2 : 2 * (P.n : Rat) * u64 * P.colSq jF + 2 * (P.n : Rat) * eta64 ≤ R.δ_col := by
      unfold Tier2BlockRegime.δ_col
      have hm := Rat.mul_le_mul_of_nonneg_left hcolLe
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
          (Rat.natCast_nonneg (a := P.n))) huNN)
      have heq : 2 * (P.n : Rat) * u64 * ((P.n : Rat) * ratSq R.M_X) =
          2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq R.M_X := by
        rw [← Rat.mul_assoc, Rat.mul_assoc (2 * (P.n : Rat)) u64 (P.n : Rat),
          Rat.mul_comm u64 (P.n : Rat), ← Rat.mul_assoc (2 * (P.n : Rat)) (P.n : Rat) u64]
      rw [heq] at hm; exact r_ar _ hm
    exact Rat.le_trans h1 h2
  have hlj2bMix := fmul_mixedRnErr hlj2F (hβFin jF) hlj2bF
  unfold MixedRnErr at hlj2bMix
  have hlj2bErr : (f64ValRat lj2b - P.colSq jF * β jF).abs ≤ R.δ_diag := by
    have h1 : (f64ValRat lj2 * f64ValRat oldB - P.colSq jF * β jF).abs ≤ R.δ_col * R.M_β := by
      change (f64ValRat lj2 * β jF - P.colSq jF * β jF).abs ≤ R.δ_col * R.M_β
      rw [← r_sub_mul, rat_abs_mul]
      exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hlj2Err (hβBd jF)
    have h2 : (f64ValRat lj2 * f64ValRat oldB).abs ≤
        ((P.n : Rat) * ratSq R.M_X + R.δ_col) * R.M_β := by
      rw [rat_abs_mul]
      have hlj2Abs : (f64ValRat lj2).abs ≤ (P.n : Rat) * ratSq R.M_X + R.δ_col := by
        rw [rat_abs_of_nn hcn2j.2.1]
        have hup := r_ar (P.colSq jF) (rat_abs_le_iff.mp hlj2Err).2
        rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
          Rat.add_comm] at hup
        exact Rat.le_trans hup (r_ar R.δ_col hcolLe)
      exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hlj2Abs (hβBd jF)
    have hm := r_ar eta64 (Rat.mul_le_mul_of_nonneg_left h2 huNN)
    have hstep := Rat.le_trans (r_tri (f64ValRat lj2b) (f64ValRat lj2 * f64ValRat oldB) _)
      (r_aa (Rat.le_trans hlj2bMix hm) h1)
    unfold Tier2BlockRegime.δ_diag
    rwa [r_u64_diag_err, ← Rat.mul_assoc u64 (P.n : Rat)] at hstep
  have hgExAbs : (P.corr β jF + P.colSq jF * β jF).abs ≤ R.M_g := by
    have h1 := P.corr_abs_le_of_bounds R.hMX R.hMy R.hMβ R.hX R.hy hβBd jF
    have h2 : (P.colSq jF * β jF).abs ≤ (P.n : Rat) * ratSq R.M_X * R.M_β := by
      unfold UnifiedProb.colSq; rw [rat_abs_mul, rat_abs_of_nn (normSq_nonneg _)]
      exact rat_mul_le_mul_nn (normSq_nonneg _) (rat_abs_nonneg _) hcolLe (hβBd jF)
    unfold Tier2BlockRegime.M_g Tier2BlockRegime.M_r
    rw [Rat.add_comm ((P.n : Rat) * ratSq R.M_X * R.M_β)]
    exact Rat.le_trans (rat_abs_add_le _ _) (r_aa h1 h2)
  have hcMix := fadd_exact_subnormal_relErr hdotF hlj2bF hcJF
  have hsumErr : ((f64ValRat dotJ + f64ValRat lj2b) - (P.corr β jF + P.colSq jF * β jF)).abs ≤
      R.δ_dot + R.δ_drift + R.δ_diag := by
    rw [r_add_sub_add]
    exact Rat.le_trans (rat_abs_add_le _ _) (r_aa hdotCorr hlj2bErr)
  have hsumAbs : (f64ValRat dotJ + f64ValRat lj2b).abs ≤
      R.M_g + (R.δ_dot + R.δ_drift + R.δ_diag) := by
    have htri := rat_abs_add_le (P.corr β jF + P.colSq jF * β jF)
      ((f64ValRat dotJ + f64ValRat lj2b) - (P.corr β jF + P.colSq jF * β jF))
    have heq : (P.corr β jF + P.colSq jF * β jF) +
        ((f64ValRat dotJ + f64ValRat lj2b) - (P.corr β jF + P.colSq jF * β jF)) =
        f64ValRat dotJ + f64ValRat lj2b := by
      rw [Rat.sub_eq_add_neg, Rat.add_comm (f64ValRat dotJ + f64ValRat lj2b),
        ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    rw [heq] at htri
    exact Rat.le_trans htri (r_aa hgExAbs hsumErr)
  have hm := Rat.mul_le_mul_of_nonneg_left hsumAbs huNN
  have hstep := Rat.le_trans (r_tri (f64ValRat cJ) (f64ValRat dotJ + f64ValRat lj2b) _)
    (r_aa (Rat.le_trans hcMix hm) hsumErr)
  unfold Tier2BlockRegime.δ_c
  rwa [r_u64_add_err] at hstep

/-- Exact FP error bound for `lpEff = lp + gw * sOther` and `lnEff = ln + gw * sOther` (`<= std3`).
-/
private theorem t2_elit_lam_err {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (jF : Fin P.p) {β : RVec P.p} (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    {gw sOther lamJ : BitVec 64} {lamVal : Rat}
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF) (hgwPos : 0 < P.gWeight gF)
    (hsOF : f64IsFinite sOther = true) (hsONN : 0 ≤ f64ValRat sOther)
    (hsOErr : (f64ValRat sOther - P.elitistOtherL1 gF β jF).abs ≤ R.δ_sg)
    (hlamF : f64IsFinite lamJ = true) (hlamV : f64ValRat lamJ = lamVal)
    (hlam0 : 0 ≤ lamVal) (hlamLe : lamVal ≤ R.M_lam)
    (haddF : f64IsFinite (f64Mul gw sOther) = true)
    (heffF : f64IsFinite (f64Add lamJ (f64Mul gw sOther)) = true) :
    (f64ValRat (f64Add lamJ (f64Mul gw sOther)) -
      (lamVal + P.gWeight gF * P.elitistOtherL1 gF β jF)).abs ≤ R.δ_lam_elit := by
  let addL1 := f64Mul gw sOther
  let lamEff := f64Add lamJ addL1
  have huNN : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
  have hothUb : P.elitistOtherL1 gF β jF ≤ (P.p : Rat) * R.M_β := by
    unfold UnifiedProb.elitistOtherL1 rangeSum
    have h1 : finSum (fun c : Fin P.p =>
      if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then (if c = jF then 0 else (β c).abs) else 0) ≤
        finSum (fun _ : Fin P.p => R.M_β) :=
      finSum_le fun c => by split; split; exact R.hMβ; exact hβBd c; exact R.hMβ
    rwa [finSum_const] at h1
  have hothNN : 0 ≤ P.elitistOtherL1 gF β jF :=
    rangeSum_nonneg fun _ _ _ => by split; exact Rat.le_refl; exact rat_abs_nonneg _
  have hgwLe : P.gWeight gF ≤ R.M_w := R.hgwHi gF
  have hsOUb : f64ValRat sOther ≤ (P.p : Rat) * R.M_β + R.δ_sg := by
    have hup := r_ar (P.elitistOtherL1 gF β jF) (rat_abs_le_iff.mp hsOErr).2
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.add_comm] at hup
    exact Rat.le_trans hup (r_ar R.δ_sg hothUb)
  have hprodNN : 0 ≤ f64ValRat gw * f64ValRat sOther :=
    Rat.mul_nonneg (hgwV.symm ▸ Rat.le_of_lt hgwPos) hsONN
  have hprodUb : f64ValRat gw * f64ValRat sOther ≤ R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) := by
    rw [hgwV]; exact rat_mul_le_mul_nn (Rat.le_of_lt hgwPos) hsONN hgwLe hsOUb
  have haddMix := fmul_mixedRnErr hgwF hsOF haddF
  unfold MixedRnErr at haddMix; rw [rat_abs_of_nn hprodNN] at haddMix
  have haddErr : (f64ValRat addL1 - P.gWeight gF * P.elitistOtherL1 gF β jF).abs ≤
      R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 := by
    have h1 : (f64ValRat gw * f64ValRat sOther - P.gWeight gF * P.elitistOtherL1 gF β jF).abs ≤
        R.M_w * R.δ_sg := by
      rw [hgwV, ← r_mul_sub, rat_abs_mul, rat_abs_of_nn (Rat.le_of_lt hgwPos)]
      exact rat_mul_le_mul_nn (Rat.le_of_lt hgwPos) (rat_abs_nonneg _) hgwLe hsOErr
    have hm := r_ar eta64 (Rat.mul_le_mul_of_nonneg_left hprodUb huNN)
    have hstep := Rat.le_trans (r_tri (f64ValRat addL1) (f64ValRat gw * f64ValRat sOther) _)
      (r_aa (Rat.le_trans haddMix hm) h1)
    rw [Rat.add_comm _ (R.M_w * R.δ_sg), ← Rat.add_assoc, ← Rat.mul_assoc u64 R.M_w] at hstep
    exact hstep
  have heffMix := fadd_exact_subnormal_relErr hlamF haddF heffF
  have hExAbs : (lamVal + P.gWeight gF * P.elitistOtherL1 gF β jF).abs ≤
      R.M_lam + R.M_w * (P.p : Rat) * R.M_β := by
    have h1 := Rat.mul_nonneg (Rat.le_of_lt hgwPos) hothNN
    rw [rat_abs_of_nn (Rat.add_nonneg hlam0 h1)]
    have h2 := rat_mul_le_mul_nn (Rat.le_of_lt hgwPos) hothNN hgwLe hothUb
    rw [← Rat.mul_assoc] at h2
    exact r_aa hlamLe h2
  have hsumAbs : (f64ValRat lamJ + f64ValRat addL1).abs ≤
      (R.M_lam + R.M_w * (P.p : Rat) * R.M_β) +
        (R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64) := by
    have htri := rat_abs_add_le (lamVal + P.gWeight gF * P.elitistOtherL1 gF β jF)
      (f64ValRat addL1 - P.gWeight gF * P.elitistOtherL1 gF β jF)
    have heq : (lamVal + P.gWeight gF * P.elitistOtherL1 gF β jF) +
        (f64ValRat addL1 - P.gWeight gF * P.elitistOtherL1 gF β jF) =
        f64ValRat lamJ + f64ValRat addL1 := by
      rw [hlamV, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (f64ValRat addL1),
        ← Rat.add_assoc (P.gWeight gF * P.elitistOtherL1 gF β jF), Rat.add_neg_cancel, Rat.zero_add]
    rw [heq] at htri
    exact Rat.le_trans htri (r_aa hExAbs haddErr)
  have hm := Rat.mul_le_mul_of_nonneg_left hsumAbs huNN
  have hstep := Rat.le_trans (r_tri (f64ValRat lamEff) (f64ValRat lamJ + f64ValRat addL1) _)
    (r_aa (Rat.le_trans heffMix hm) (by
      have heq : f64ValRat lamJ + f64ValRat addL1 -
          (lamVal + P.gWeight gF * P.elitistOtherL1 gF β jF) =
          f64ValRat addL1 - P.gWeight gF * P.elitistOtherL1 gF β jF := by
        rw [hlamV, r_add_sub_add, Rat.sub_self, Rat.zero_add]
      rw [heq]; exact haddErr))
  unfold Tier2BlockRegime.δ_lam_elit
  rwa [r_u64_add_err] at hstep

/-! ## 2. Direct ElitIdentMem Load/Store Wrappers & C0 Subexpressions -/

private def ElitIdentMem (probPtr stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (sb : VsolvBufs) (betaWs rWs : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st { sb with betaWs := betaWs, rWs := rWs } ⋆ R

private theorem elitIdent_view {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} :
    ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m ↔
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 stPtr [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
          st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
          st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
          st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
        array64 st.pBeta betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pR rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
        array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
        array64 st.pRTmp sb.rTmpWs ⋆ R) m := by
  unfold ElitIdentMem ProbMem BwenProbMem BwenProbStruct.toWords
    VsolvStateMem BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenCertOutStruct.toWords
  dsimp only [List.cons_append, List.nil_append]
  exact ⟨fun h => fperm% h, fun h => fperm% h⟩

private theorem wp_elit_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (fperm% (elitIdent_view.mp hm)), hk⟩

private theorem wp_elit_ld_st {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 21)
    (hv : ([st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
      st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
      st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
      st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] :
        List (BitVec 64))[i]'(list_lt 21 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 21 rfl hi) (fperm% (elitIdent_view.mp hm)), hk⟩

private theorem wp_elit_ld_gPtr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m) (hng : ps.nGroups ≠ 0#64)
    (ha : a.val = ps.pGroupPtr + j * 4#64) (hj : j.toNat < pb.gPtrWs.length)
    (hk : wp Γ Q X (k (pb.gPtrWs[j.toNat]'hj)) m) : wp Γ Q X (.load i32 a k) m := by
  have hm' := elitIdent_view.mp hm; simp only [hng, ↓reduceIte] at hm'
  exact ⟨pb.gPtrWs[j.toNat]'hj, (ha.trans (bv64_addr_idx4 ps.pGroupPtr j)) ▸
    loadVal_array (t := i32) (by decide) hj (fperm% hm'), hk⟩

private theorem wp_elit_ld_gKind {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m) (hng : ps.nGroups ≠ 0#64)
    (ha : a.val = ps.pGroupKind + j * 4#64) (hj : j.toNat < pb.gKindWs.length)
    (hk : wp Γ Q X (k (pb.gKindWs[j.toNat]'hj)) m) : wp Γ Q X (.load i32 a k) m := by
  have hm' := elitIdent_view.mp hm; simp only [hng, ↓reduceIte] at hm'
  exact ⟨pb.gKindWs[j.toNat]'hj, (ha.trans (bv64_addr_idx4 ps.pGroupKind j)) ▸
    loadVal_array (t := i32) (by decide) hj (fperm% hm'), hk⟩

private theorem wp_elit_ld_gW {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m) (hng : ps.nGroups ≠ 0#64)
    (ha : a.val = ps.pGroupW + j * 8#64) (hj : j.toNat < pb.gWws.length)
    (hk : wp Γ Q X (k (pb.gWws[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  have hm' := elitIdent_view.mp hm; simp only [hng, ↓reduceIte] at hm'
  exact ⟨pb.gWws[j.toNat]'hj, (ha.trans (bv64_addr_idx ps.pGroupW j)) ▸
    loadVal_array64 hj (fperm% hm'), hk⟩

private theorem wp_elit_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (ha : a.val = st.pBeta + j * 8#64) (hj : j.toNat < betaWs.length)
    (hk : wp Γ Q X (k (betaWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨betaWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx st.pBeta j)) ▸ loadVal_array64 hj (fperm% (elitIdent_view.mp hm)), hk⟩

private theorem wp_elit_st_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {v : Arg Val f64} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (ha : a.val = st.pBeta + j * 8#64) (hj : j.toNat < betaWs.length)
    (hk : ∀ m', ElitIdentMem probPtr stPtr ps pb st sb (betaWs.set j.toNat v.val) rWs R m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr := ha.trans (bv64_addr_idx st.pBeta j)
  let ⟨hok, hst⟩ := store_array64_f64 (a := st.pBeta) v.val hj (fperm% (elitIdent_view.mp hm))
  ⟨haddr ▸ hok, hk _ (elitIdent_view.mpr (fperm% (haddr ▸ hst)))⟩

private theorem wp_elit_ld_cn2 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (ha : a.val = st.pColNorm2 + j * 8#64) (hj : j.toNat < sb.cn2Ws.length)
    (hk : wp Γ Q X (k (sb.cn2Ws[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨sb.cn2Ws[j.toNat]'hj,
    (ha.trans (bv64_addr_idx st.pColNorm2 j)) ▸ loadVal_array64 hj (fperm% (elitIdent_view.mp hm)),
    hk⟩

private theorem wp_elit_ld_rho {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (ha : a.val = ps.pRho + j * 8#64) (hj : j.toNat < pb.rhoWs.length)
    (hk : wp Γ Q X (k (pb.rhoWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.rhoWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pRho j)) ▸ loadVal_array64 hj (fperm% (elitIdent_view.mp hm)), hk⟩

private theorem wp_elit_ld_lp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (ha : a.val = ps.pLamPos + j * 8#64) (hj : j.toNat < pb.lpWs.length)
    (hk : wp Γ Q X (k (pb.lpWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lpWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLamPos j)) ▸ loadVal_array64 hj (fperm% (elitIdent_view.mp hm)),
    hk⟩

private theorem wp_elit_ld_ln {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (ha : a.val = ps.pLamNeg + j * 8#64) (hj : j.toNat < pb.lnWs.length)
    (hk : wp Γ Q X (k (pb.lnWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lnWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLamNeg j)) ▸ loadVal_array64 hj (fperm% (elitIdent_view.mp hm)),
    hk⟩

private theorem wp_elit_ld_lo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (ha : a.val = ps.pLo + j * 8#64) (hj : j.toNat < pb.loWs.length)
    (hk : wp Γ Q X (k (pb.loWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.loWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLo j)) ▸ loadVal_array64 hj (fperm% (elitIdent_view.mp hm)), hk⟩

private theorem wp_elit_ld_hi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (ha : a.val = ps.pHi + j * 8#64) (hj : j.toNat < pb.hiWs.length)
    (hk : wp Γ Q X (k (pb.hiWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.hiWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pHi j)) ▸ loadVal_array64 hj (fperm% (elitIdent_view.mp hm)), hk⟩

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨ht, he⟩

private theorem col_addr_eq_ei {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ 1048576 := P.hn.2
  have hjM : j.toNat ≤ 1048576 := Nat.le_trans (Nat.le_of_lt hj) P.hp.2
  have hjn : j.toNat * P.n ≤ 1048576 * 1048576 := Nat.mul_le_mul hjM hnM
  have hjnLt : j.toNat * P.n < 2 ^ 64 := Nat.lt_of_le_of_lt hjn (by decide)
  have h8jnLt : 8 * (j.toNat * P.n) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hjn) (by decide)
  have hjn8Lt : j.toNat * P.n * 8 < 2 ^ 64 := by rw [Nat.mul_comm]; exact h8jnLt
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjnLt, Nat.mod_eq_of_lt hjn8Lt,
    Nat.mod_eq_of_lt h8jnLt, Nat.mul_comm 8]

private theorem col_fit_ei {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    j.toNat * P.n + P.n ≤ pb.xWs.length := by
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (Nat.succ_le_of_lt hj)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1
  exact hxL ▸ h1

private theorem colSlice_getD_ei {xWs : List (BitVec 64)} {off n : Nat}
    (hb : off + n ≤ xWs.length) (i : Fin n) :
    ((xWs.drop off).take n).getD i.val 0#64 = xWs.getD (off + i.val) 0#64 := by
  have hlen : ((xWs.drop off).take n).length = n := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hb)]
  have hiL : i.val < ((xWs.drop off).take n).length := hlen.symm ▸ i.isLt
  have hio : off + i.val < xWs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt off) hb
  rw [getD_eq_getElem _ _ _ hiL, List.getElem_take, List.getElem_drop,
    getElem_eq_getD xWs 0#64 hio rfl]

private theorem dot_elitIdent_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [f64] → Expr Val Cont [f64]}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    {args : Tup (Arg Val) [i64, i64, i64]}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, st.pR, ps.n, ()))
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : rWs.length = P.n)
    (hk : ∀ (dotVal : BitVec 64),
      ((∀ i : Fin P.n, f64IsFinite (rWs.getD i.val 0#64) = true) →
       2 * finSum (fun i : Fin P.n => (P.X i ⟨j.toNat, hj⟩ * f64ValRat (rWs.getD i.val 0#64)).abs) +
         2 * (P.n : Rat) * eta64 < pow2Z 900 →
       f64IsFinite dotVal = true ∧
       (f64ValRat dotVal - dot (P.col ⟨j.toNat, hj⟩) (fun i =>
         f64ValRat (rWs.getD i.val 0#64))).abs ≤
         2 * (P.n : Rat) * u64 * finSum (fun i : Fin P.n =>
           (P.X i ⟨j.toNat, hj⟩ * f64ValRat (rWs.getD i.val 0#64)).abs) + 2 * (P.n : Rat) * eta64) →
      wp Γ Q X (k (dotVal, ())) m) :
    wp Γ Q X (Expr.call "bwen_vsolv_dot" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit_ei hVal hj
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine head_wp_call hargs ?_
  refine hDot _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, rWs,
    ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R, hm, ?_, ?_, ?_, ?_, fun r hAcc _ => ?_⟩
  · intro mR hmR
    refine ⟨?_, ?_⟩
    · rw [col_addr_eq_ei hVal hj]; unfold ElitIdentMem ProbMem at hmR
      rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hmR
      exact ⟨_, fperm% hmR⟩
    · unfold ElitIdentMem VsolvStateMem at hmR
      exact ⟨_, fperm% hmR⟩
  · rw [List.length_take, List.length_drop, hPn, Nat.min_eq_left (Nat.le_sub_of_add_le' hfit)]
  · exact hrL.trans hPn.symm
  · exact hPn.symm ▸ Nat.lt_of_le_of_lt hnM (by decide)
  · refine hk r fun hrFin h900 => ?_
    have hXfin : ∀ i : Fin ps.n.toNat,
        f64IsFinite (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64) = true ∧
        f64IsFinite (rWs.getD i.val 0#64) = true := fun i => by
      have hiP : i.val < P.n := hPn ▸ i.isLt
      rw [colSlice_getD_ei hfit ⟨i.val, hiP⟩]
      exact ⟨(hX ⟨i.val, hiP⟩ ⟨j.toNat, hj⟩).1, hrFin ⟨i.val, hiP⟩⟩
    have hEqAbs : finSum (fun i : Fin ps.n.toNat =>
          (f64ValRat (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64) *
            f64ValRat (rWs.getD i.val 0#64)).abs) =
        finSum (fun i : Fin P.n =>
          (P.X i ⟨j.toNat, hj⟩ * f64ValRat (rWs.getD i.val 0#64)).abs) := by
      have aux : ∀ (m : Nat) (hm : m = P.n) (f : Fin m → Rat) (g : Fin P.n → Rat),
          (∀ i : Fin m, f i = g ⟨i.val, hm ▸ i.isLt⟩) → finSum f = finSum g := by
        intro m hm; subst hm; intro f g h; exact finSum_congr h
      exact aux ps.n.toNat hPn _ _ fun i => by
        dsimp only
        rw [colSlice_getD_ei hfit ⟨i.val, hPn ▸ i.isLt⟩,
          (hX ⟨i.val, hPn ▸ i.isLt⟩ ⟨j.toNat, hj⟩).2]
    have hEqDot : dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64))
          (fun i => f64ValRat (rWs.getD i.val 0#64)) =
        dot (P.col ⟨j.toNat, hj⟩) (fun i => f64ValRat (rWs.getD i.val 0#64)) := by
      unfold dot UnifiedProb.col
      have aux : ∀ (m : Nat) (hm : m = P.n) (f : Fin m → Rat) (g : Fin P.n → Rat),
          (∀ i : Fin m, f i = g ⟨i.val, hm ▸ i.isLt⟩) → finSum f = finSum g := by
        intro m hm; subst hm; intro f g h; exact finSum_congr h
      exact aux ps.n.toNat hPn _ _ fun i => by
        dsimp only
        rw [colSlice_getD_ei hfit ⟨i.val, hPn ▸ i.isLt⟩,
          (hX ⟨i.val, hPn ▸ i.isLt⟩ ⟨j.toNat, hj⟩).2]
    have hres := hAcc (hPn.symm ▸ hnM) hXfin (by rw [hEqAbs, hPn]; exact h900)
    rw [hEqDot, hEqAbs, hPn] at hres; exact ⟨hres.1, hres.2.1⟩

private theorem axpy_elitIdent_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr j negDiff : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont [f64]}
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    {args : Tup (Arg Val) [i64, i64, f64, i64]}
    (hargs : vals args = (st.pR, ps.pX + j * ps.n * 8#64, negDiff, ps.n, ()))
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : rWs.length = P.n)
    (hk : ∀ (rWs' : List (BitVec 64)) (m' : Mem 64),
      rWs'.length = P.n → ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs' R m' →
      (∀ i : Fin P.n, f64IsFinite negDiff = true → f64IsFinite (rWs.getD i.val 0#64) = true →
        rWs'.getD i.val 0#64 =
          f64Fma negDiff (pb.xWs.getD (j.toNat * P.n + i.val) 0#64) (rWs.getD i.val 0#64)) →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call "bwen_vsolv_axpy" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit_ei hVal hj
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let Rrest : Mem 64 → Prop :=
    BwenProbMem probPtr ps ⋆ array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
      (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    BwenVsolvStateMem stPtr st ⋆ array64 st.pBeta betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
    array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R
  have hmAx : (array64 st.pR rWs ⋆
    array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Rrest) m := by
    rw [col_addr_eq_ei hVal hj]; unfold ElitIdentMem ProbMem VsolvStateMem at hm
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hm
    dsimp only [Rrest]; exact fperm% hm
  refine head_wp_call hargs ?_
  refine hAxpy _ m _ X ⟨rWs, (pb.xWs.drop (j.toNat * P.n)).take P.n, Rrest, hmAx,
    hrL.trans hPn.symm,
    by rw [List.length_take, List.length_drop, hPn, Nat.min_eq_left (Nat.le_sub_of_add_le' hfit)],
    hPn.symm ▸ Nat.lt_of_le_of_lt hnM (by decide), fun rWs' m' hrL' hm' hFma => ?_⟩
  have hmRe : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs' R m' := by
    rw [col_addr_eq_ei hVal hj] at hm'; unfold ElitIdentMem ProbMem VsolvStateMem
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit]
    dsimp only [Rrest] at hm'; exact fperm% hm'
  refine hk rWs' m' (hrL'.trans hPn) hmRe fun i hscF hrF => ?_
  have h1 := hFma ⟨i.val, hPn.symm ▸ i.isLt⟩ hscF (by
    rw [colSlice_getD_ei hfit i]
    exact (hX i ⟨j.toNat, hj⟩).1) hrF
  rwa [colSlice_getD_ei hfit i] at h1

private c0_subexpr! elitLoop2Sub from bwen_vsolv_update_group_elitist_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr! elitProxSub from elitLoop2Sub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_call "bwen_vsolv_dot", callSkip 1,
   to_group, entry]

private theorem iv_not_nan_decide {x : BitVec 64}
    (h : ¬((9218868437227405312 : Nat) < x.toNat % 2 ^ 63)) :
    decide ((9218868437227405312#64 : BitVec 64).toNat <
      (x &&& 9223372036854775807#64).toNat) = false := by
  refine decide_eq_false_iff_not.mpr fun hlt => h ?_
  have hand : (x &&& 9223372036854775807#64).toNat = x.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (9223372036854775807#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rwa [hand] at hlt

private theorem elit_ident_prox_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {aJ cJ lpJ lnJ loJ hiJ : BitVec 64} {Jprox : Cont [f64]} {m1 : Mem 64}
    (hGood : ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ)
    (hJprox : Jprox (vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ, ()) m1) :
    wp Γ Q X (elitProxSub aJ cJ lpJ lnJ loJ hiJ (Jprox, ())) m1 := by
  unfold elitProxSub
  rcases hGood with ⟨hcF, haF, haPos, hlpF, hlnF, hloD, hhiD, hBrP, hBrN⟩
  have haGt0 : fcmpLeaf .gt .d aJ 0#64 = true := (fcmpLeaf_gt_zero_iff haF).mpr haPos
  fsteps_straight
  refine wp_jnz_t haGt0 ?_; fsteps_straight
  refine wp_join_same_eb (ts := [f64])
    (fun (xUnc, ()) => f64IsFinite xUnc = true ∧
      xUnc = (if fcmpLeaf .gt .d cJ lpJ then f64Div (f64Sub cJ lpJ) aJ
              else if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then f64Div (f64Add cJ lnJ) aJ
              else 0#64))
    (fun Jx hJx => ?_) (fun _ (xUnc, ()) ⟨hxF, hxEq⟩ => ?_)
  · fsteps_straight
    refine wp_jnz_split (fun hgt => ?_) (fun hgtF => ?_)
    · dsimp only [Arg.val] at hgt
      fsteps_straight; rename_i numSub hnumSub hqPos; revert r hqPos; intro qPos hqPos
      have ⟨hsubNN, _, hdivNN, hqF⟩ := hBrP ((fcmpLeaf_eq_rat_gt hcF hlpF).mp hgt)
      have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumSub hsubNN
      rw [hnumEq] at hqPos
      have hqEq := floatResultRel_eq_pack_of_res_not_nan hqPos hdivNN
      exact hJx (qPos, ()) ⟨hqEq ▸ hqF, by rw [hqEq]; simp only [hgt, ↓reduceIte]⟩
    · dsimp only [Arg.val] at hgtF
      fsteps_straight
      refine wp_join_same_eb (ts := [f64])
        (fun (xUnc2, ()) => f64IsFinite xUnc2 = true ∧
          xUnc2 = (if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then f64Div (f64Add cJ lnJ) aJ
                   else 0#64))
        (fun Jx2 hJx2 => ?_) (fun _ (xUnc2, ()) ⟨hxF2, hxEq2⟩ => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun hlt => ?_) (fun hltF => ?_)
        · change fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true at hlt
          fsteps_straight; rename_i numAdd hnumAdd hqNeg; revert r hqNeg; intro qNeg hqNeg
          have hltR : f64ValRat cJ < -f64ValRat lnJ := by
            rw [← f64ValRat_neg]
            exact (fcmpLeaf_eq_rat_lt hcF (by rwa [f64IsFinite_fneg])).mp hlt
          have ⟨haddNN, _, hdivNN, hqF⟩ := hBrN hltR
          have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumAdd haddNN
          rw [hnumEq] at hqNeg
          have hqEq := floatResultRel_eq_pack_of_res_not_nan hqNeg hdivNN
          exact hJx2 (qNeg, ()) ⟨hqEq ▸ hqF, by rw [hqEq]; simp only [hlt, ↓reduceIte]⟩
        · change fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = false at hltF
          fsteps_straight
          exact hJx2 (0#64, ())
            ⟨f64IsFinite_zero, by simp only [hltF, Bool.false_eq_true, ↓reduceIte]⟩
      · dsimp only [Blocks.get] at *; fsteps_straight
        exact hJx (xUnc2, ())
          ⟨hxF2, by simp only [hgtF, Bool.false_eq_true, ↓reduceIte]; exact hxEq2⟩
  · dsimp only [Blocks.get] at *
    refine wp_join_same_eb (ts := [f64])
      (fun (cl, ()) => cl = (if fcmpLeaf .lt .d xUnc loJ then loJ
        else if fcmpLeaf .gt .d xUnc hiJ then hiJ else xUnc))
      (fun Jcl hJcl => ?_) (fun _ (cl, ()) hcl => ?_)
    · refine wp_join0_same_eb False (fun _ _ => ?_) (fun _ hF => False.elim hF)
      fsteps_straight
      refine wp_jnz_f (iv_not_nan_decide (not_iv_is_nan_of_fin hxF)) ?_; fsteps_straight
      refine wp_jnz_f (iv_not_nan_decide hloD) ?_; fsteps_straight
      refine wp_jnz_f (iv_not_nan_decide hhiD) ?_; fsteps_straight
      refine wp_jnz_split (fun hlt => ?_) (fun hltF => ?_)
      · dsimp only [Arg.val] at hlt; fsteps_straight
        exact hJcl (loJ, ()) (by simp only [hlt, ↓reduceIte])
      · dsimp only [Arg.val] at hltF; fsteps_straight
        refine wp_jnz_split (fun hgt => ?_) (fun hgtF => ?_)
        · dsimp only [Arg.val] at hgt; fsteps_straight
          exact hJcl (hiJ, ()) (by simp only [hltF, hgt, Bool.false_eq_true, ↓reduceIte])
        · dsimp only [Arg.val] at hgtF; fsteps_straight
          exact hJcl (xUnc, ()) (by simp only [hltF, hgtF, Bool.false_eq_true, ↓reduceIte])
    · dsimp only [Blocks.get] at *; fsteps_straight
      have hv : vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ = cl := by
        unfold vsolvScalarProxStep
        simp only [haGt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hxEq, hcl]
      rw [← hv]; exact hJprox

/-! ## 3. Main Elitist Inactive-Zero Identification WP (`bwen_vsolv_update_group_elitist_ident_wp`)
-/

private structure BoxP (P : Prop) : Prop where
  unbox : P

/-- Loop 2 WP for `bwen_vsolv_update_group_elitist_ident_wp` (`<= std3`, zero `maxHeartbeats`). -/
private theorem elit_ident_loop2_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g0 g1 gw sG : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {mem : Mem 64} {sInit : Fin P.effNg → Rat} {ε0 : Rat}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hVal : ValidatedProb ps pb P) (hbL : sb.betaWs.length = P.p)
    (hrL : sb.rWs.length = P.n) (hcn2L : sb.cn2Ws.length = P.p)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKind : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hcn2 : ColNorm2Tier2Ok P sb.cn2Ws)
    (hβ0Fin : ∀ c : Fin P.p, f64IsFinite (sb.betaWs.getD c.val 0#64) = true)
    (hr0Fin : ∀ i : Fin P.n, f64IsFinite (sb.rWs.getD i.val 0#64) = true)
    (hr0Drift : ∀ i : Fin P.n,
      (f64ValRat (sb.rWs.getD i.val 0#64) - P.res (fun c =>
        f64ValRat (sb.betaWs.getD c.val 0#64)) i).abs ≤
        tier2DriftBound T2.R (P.g0 gF))
    (hHead0 : Tier2Headroom T2.R (P.g1 gF - P.g0 gF) 1 (fun c =>
      f64ValRat (sb.betaWs.getD c.val 0#64)) sInit)
    (_hε0NN : 0 ≤ ε0)
    (hObj0 : P.unifiedObj (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) sInit -
      P.unifiedObj T2.βstar T2.sStar ≤ ε0)
    (hBudget : ε0 + ((P.g1 gF - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk ≤ T2.ε_ident)
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hsGF : f64IsFinite sG = true) (hsGNN : 0 ≤ f64ValRat sG)
    (hsGErr : (f64ValRat sG - P.blockL1 gF (fun c => f64ValRat (sb.betaWs.getD c.val 0#64))).abs ≤
      sgDriftBound T2.R (P.g1 gF - P.g0 gF) 0)
    (hm0 : ElitIdentMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs R mem)
    (hQ : BoxP (∀ (md : BitVec 64) (betaWs' rWs' : List (BitVec 64)) (ml : Mem 64),
      betaWs'.length = P.p → rWs'.length = P.n →
      ElitIdentMem probPtr stPtr ps pb st sb betaWs' rWs' R ml →
      let β0 : RVec P.p := fun c => f64ValRat (sb.betaWs.getD c.val 0#64)
      let β' : RVec P.p := fun c => f64ValRat (betaWs'.getD c.val 0#64)
      (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) →
        betaWs'.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) →
      (∀ c : Fin P.p, f64IsFinite (betaWs'.getD c.val 0#64) = true) →
      P.BoxFeas β' →
      (∀ i : Fin P.n, f64IsFinite (rWs'.getD i.val 0#64) = true) →
      (∀ i : Fin P.n,
        (f64ValRat (rWs'.getD i.val 0#64) - P.res β' i).abs ≤ tier2DriftBound T2.R (P.g1 gF)) →
      (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → T2.βstar j = 0 → β' j = 0) →
      (∃ s' : Fin P.effNg → Rat, P.NormBounds β' s' ∧ (∀ g', g' ≠ gF → s' g' = sInit g') ∧
        P.unifiedObj β' s' ≤ P.unifiedObj β0 sInit +
          ((P.g1 gF - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk) →
      Q (md, ()) ml)) :
    wp Γ Q X (elitLoop2Sub probPtr stPtr ps.n g0 g1 gw sG) mem := by
  have hpM := P.hp.2
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hColX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heffEq : P.elitistEffWeight gF = P.gWeight gF := by
    unfold UnifiedProb.elitistEffWeight; rw [hKind]; rfl
  have hgwGt0 : fcmpLeaf .gt .d gw 0#64 = true :=
    (fcmpLeaf_gt_zero_iff hgwF).mpr (hgwV.symm ▸ hgwPos)
  let β0 : RVec P.p := fun c => f64ValRat (sb.betaWs.getD c.val 0#64)
  unfold elitLoop2Sub
  fsteps_straight
  refine wp_loop_inv (ts := [f64, i64, f64])
    (fun (sG2, j, _, ()) ml => P.g0 gF ≤ j.toNat ∧ j.toNat ≤ P.g1 gF ∧
      ∃ betaWsL rWsL : List (BitVec 64),
        betaWsL.length = P.p ∧ rWsL.length = P.n ∧
        ElitIdentMem probPtr stPtr ps pb st sb betaWsL rWsL R ml ∧
        let βL : RVec P.p := fun c => f64ValRat (betaWsL.getD c.val 0#64)
        (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < j.toNat) →
          betaWsL.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) ∧
        (∀ c : Fin P.p, f64IsFinite (betaWsL.getD c.val 0#64) = true) ∧
        (∀ i : Fin P.n, f64IsFinite (rWsL.getD i.val 0#64) = true) ∧
        (∀ i : Fin P.n,
          (f64ValRat (rWsL.getD i.val 0#64) - P.res βL i).abs ≤ tier2DriftBound T2.R j.toNat) ∧
        f64IsFinite sG2 = true ∧ 0 ≤ f64ValRat sG2 ∧
        (f64ValRat sG2 - P.blockL1 gF βL).abs ≤ sgDriftBound T2.R (P.g1 gF - P.g0 gF) (j.toNat -
          P.g0 gF) ∧
        (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < j.toNat → T2.βstar k = 0 → βL k = 0) ∧
        ∃ sL : Fin P.effNg → Rat,
          (∀ g', g' ≠ gF → sL g' = sInit g') ∧
          Tier2Headroom T2.R (P.g1 gF - j.toNat) 1 βL sL ∧
          P.unifiedObj βL sL ≤ P.unifiedObj β0 sInit +
            ((j.toNat - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk)
    (fun (_, j, _, ()) _ => P.g1 gF - j.toNat)
    (fun J2 hJ2 => by
      fsteps_straight
      refine hJ2 (sG, g0, 0#64, ()) mem
        ⟨hg0Eq ▸ Nat.le_refl _, hg0Eq.symm ▸ Nat.le_of_lt hg01, sb.betaWs, sb.rWs, hbL, hrL, hm0,
        fun _ _ => rfl, hβ0Fin, hr0Fin, hg0Eq.symm ▸ hr0Drift, hsGF, hsGNN,
        by rw [hg0Eq, Nat.sub_self]; exact hsGErr,
        fun _ h1 h2 _ => absurd (Nat.lt_of_le_of_lt h1 (hg0Eq ▸ h2)) (Nat.lt_irrefl _),
        sInit, fun _ _ => rfl, hg0Eq.symm ▸ hHead0, ?_⟩
      rw [hg0Eq, Nat.sub_self, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]
      exact Rat.le_refl)
    (fun J2 (sG2, j, maxDiff, ()) ml hinv2 ih2 => ?_)
  clear hm0
  rcases hinv2 with ⟨hjGe, hjLe, betaWsL, rWsL, hbLL, hrLL, hmL, hLoc, hβFin, hrFin, hrDrift,
    hsG2F, hsG2NN, hsG2Err, hIdentPrev, sL, hsLEq, hHeadL, hObjL⟩
  let βL : RVec P.p := fun c => f64ValRat (betaWsL.getD c.val 0#64)
  fsteps_straight
  refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLtG1 : j.toNat < g1.toNat := decide_eq_true_iff.mp hjLtB
    have hjLt : j.toNat < P.g1 gF := hg1Eq ▸ hjLtG1
    have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    let jF : Fin P.p := ⟨j.toNat, hjp⟩
    have hjb : j.toNat < betaWsL.length := hbLL.symm ▸ hjp
    have hjcn2 : j.toNat < sb.cn2Ws.length := hcn2L.symm ▸ hjp
    have hjrho : j.toNat < pb.rhoWs.length := hrhoL.symm ▸ hjp
    have hjlp : j.toNat < pb.lpWs.length := hlpL.symm ▸ hjp
    have hjln : j.toNat < pb.lnWs.length := hlnL.symm ▸ hjp
    have hjlo : j.toNat < pb.loWs.length := hloL.symm ▸ hjp
    have hjhi : j.toNat < pb.hiWs.length := hhiL.symm ▸ hjp
    have hβBd : ∀ c : Fin P.p, (βL c).abs ≤ T2.R.M_β := fun c => tier2Headroom_abs_le hHeadL c
    have holdEq : betaWsL[j.toNat]'hjb = betaWsL.getD jF.val 0#64 :=
      getElem_eq_getD betaWsL 0#64 hjb rfl
    have hcn2G : sb.cn2Ws[j.toNat]'hjcn2 = sb.cn2Ws.getD jF.val 0#64 :=
      getElem_eq_getD sb.cn2Ws 0#64 hjcn2 rfl
    have hrhoG : pb.rhoWs[j.toNat]'hjrho = pb.rhoWs.getD jF.val 0#64 :=
      getElem_eq_getD pb.rhoWs 0#64 hjrho rfl
    have hlpG : pb.lpWs[j.toNat]'hjlp = pb.lpWs.getD jF.val 0#64 :=
      getElem_eq_getD pb.lpWs 0#64 hjlp rfl
    have hlnG : pb.lnWs[j.toNat]'hjln = pb.lnWs.getD jF.val 0#64 :=
      getElem_eq_getD pb.lnWs 0#64 hjln rfl
    have hloG : pb.loWs[j.toNat]'hjlo = pb.loWs.getD jF.val 0#64 :=
      getElem_eq_getD pb.loWs 0#64 hjlo rfl
    have hhiG : pb.hiWs[j.toNat]'hjhi = pb.hiWs.getD jF.val 0#64 :=
      getElem_eq_getD pb.hiWs 0#64 hjhi rfl
    have hsubLt : jF.val - P.g0 gF < P.g1 gF - P.g0 gF := Nat.sub_lt_sub_right hjGe hjLt
    fsteps_straight
    refine wp_elit_ld_prob 3 ps.pX hmL rfl (by decide) rfl ?_; fsteps_straight
    refine wp_elit_ld_st 9 st.pBeta hmL rfl (by decide) rfl ?_; fsteps_straight
    refine wp_elit_ld_beta j hmL rfl hjb ?_; fsteps_straight
    refine wp_join_same_eb (ts := [f64])
      (fun (sOther, ()) => f64IsFinite sOther = true ∧ 0 ≤ f64ValRat sOther ∧
        (f64ValRat sOther - P.elitistOtherL1 gF βL jF).abs ≤
          sgDriftBound T2.R (P.g1 gF - P.g0 gF) (jF.val - P.g0 gF) +
            2 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64 * T2.R.M_β + eta64 ∧
        (f64ValRat sOther - P.elitistOtherL1 gF βL jF).abs ≤ T2.R.δ_sg)
      (fun JsO hJsO => ?_) (fun _ (sOther, ()) ⟨hsOF, hsONN, hsOErr1, hsOErr⟩ => ?_)
    · fsteps_straight
      refine wp_jnz_t hgwGt0 ?_; fsteps_straight
      rename_i hrawRel
      refine wp_join_same_eb (ts := [f64])
        (fun (cl, ()) => cl = if fcmpLeaf .lt .d r 0#64 then 0#64 else r)
        (fun Jcl hJcl => ?_) (fun _ (cl, ()) hcl => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun hlt => ?_) (fun hltF => ?_)
        · change fcmpLeaf .lt .d r 0#64 = true at hlt; fsteps_straight
          exact hJcl (0#64, ()) (by simp only [hlt, ↓reduceIte])
        · change fcmpLeaf .lt .d r 0#64 = false at hltF; fsteps_straight
          exact hJcl (r, ()) (by simp only [hltF, Bool.false_eq_true, ↓reduceIte])
      · dsimp only [Blocks.get] at *; fsteps_straight
        have hsub := elitist_s_other_pure T2.R gF hjGe hjLt hsubLt hβBd hsG2F hsG2NN hsG2Err
          (hβFin jF) rfl
        rw [holdEq] at hrawRel
        have hrawEq := floatResultRel_eq_pack_of_res_not_nan hrawRel hsub.1
        exact hJsO (cl, ()) (by rw [hcl, hrawEq]; exact hsub.2.2)
    · dsimp only [Blocks.get] at *; fsteps_straight
      refine wp_elit_ld_st 12 st.pColNorm2 hmL rfl (by decide) rfl ?_; fsteps_straight
      refine wp_elit_ld_cn2 j hmL rfl hjcn2 ?_; fsteps_straight
      refine wp_elit_ld_prob 7 ps.pRho hmL rfl (by decide) rfl ?_; fsteps_straight
      refine wp_elit_ld_rho j hmL rfl hjrho ?_; fsteps_straight
      rename_i a1 ha1Rel haJRel; revert r haJRel; intro aJ haJRel
      refine wp_elit_ld_st 15 st.pR hmL rfl (by decide) rfl ?_; fsteps_straight
      refine dot_elitIdent_wp hDot rfl hmL hVal hjp hrLL fun dotVal hdotSpec => ?_
      fsteps_straight
      rename_i lj2b hlj2bRel cJ hcJRel haddL1Rel; revert r haddL1Rel; intro addL1 haddL1Rel
      refine wp_elit_ld_prob 5 ps.pLamPos hmL rfl (by decide) rfl ?_; fsteps_straight
      refine wp_elit_ld_lp j hmL rfl hjlp ?_; fsteps_straight
      rename_i hlpEffRel; revert r hlpEffRel; intro lpEff hlpEffRel
      refine wp_elit_ld_prob 6 ps.pLamNeg hmL rfl (by decide) rfl ?_; fsteps_straight
      refine wp_elit_ld_ln j hmL rfl hjln ?_; fsteps_straight
      rename_i hlnEffRel; revert r hlnEffRel; intro lnEff hlnEffRel
      refine wp_elit_ld_prob 8 ps.pLo hmL rfl (by decide) rfl ?_; fsteps_straight
      refine wp_elit_ld_lo j hmL rfl hjlo ?_; fsteps_straight
      refine wp_elit_ld_prob 9 ps.pHi hmL rfl (by decide) rfl ?_; fsteps_straight
      refine wp_elit_ld_hi j hmL rfl hjhi ?_; fsteps_straight
      rw [hcn2G, hrhoG] at ha1Rel; rw [hcn2G, holdEq] at hlj2bRel
      rw [hlpG] at hlpEffRel; rw [hlnG] at hlnEffRel
      have hCj := hCoord jF
      have hdotPre := tier2_dot_precond_corr T2.R (j := jF) (Nat.le_of_lt hjp) hβBd hrDrift
      have ⟨hdotF, hdotErr⟩ := hdotSpec hrFin hdotPre.2.1
      have hStep := elitist_coord_step_pure T2.R gF (Or.inr (Or.inl hKind)) jF hjGe hjLt
        hcn2 hβFin hrFin hrDrift hHeadL hgwF (hgwV.trans heffEq.symm) hsOF hsONN
        (fun _ => hsOErr) hCj.2.2.2.2.1 hCj.2.2.2.2.2.1 hCj.1 hCj.2.1 hCj.2.2.1 hCj.2.2.2.1
        hCj.2.2.2.2.2.2.1 hCj.2.2.2.2.2.2.2 (fun i => hColX i jF) hdotF hdotErr
      rcases hStep with ⟨hOps, hProxGood, hNewF, hNewBd,
        ⟨sL', hsL'Eq, hHead', hObjStep, _⟩, hDiffStep⟩
      have ha1Eq := floatResultRel_eq_pack_of_res_not_nan ha1Rel hOps.1
      rw [ha1Eq] at haJRel
      have haJEq := floatResultRel_eq_pack_of_res_not_nan haJRel hOps.2.2.1
      have hlj2bEq := floatResultRel_eq_pack_of_res_not_nan hlj2bRel hOps.2.2.2.1
      rw [hlj2bEq] at hcJRel
      have hcJEq := floatResultRel_eq_pack_of_res_not_nan hcJRel hOps.2.2.2.2.2.1
      have haddEq := floatResultRel_eq_pack_of_res_not_nan haddL1Rel hOps.2.2.2.2.2.2.1
      rw [haddEq] at hlpEffRel hlnEffRel
      have hlpEq := floatResultRel_eq_pack_of_res_not_nan hlpEffRel hOps.2.2.2.2.2.2.2.2.1
      have hlnEq := floatResultRel_eq_pack_of_res_not_nan hlnEffRel hOps.2.2.2.2.2.2.2.2.2
      let newB := vsolvScalarProxStep cJ aJ lpEff lnEff
        (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64)
      have hNewZero : T2.βstar jF = 0 → newB = 0#64 := fun hZero => by
        have hObjNow : P.unifiedObj βL sL - P.unifiedObj T2.βstar T2.sStar ≤ T2.ε_ident := by
          have h1 : ((j.toNat - P.g0 gF : Nat) : Rat) ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) :=
            Rat.natCast_le_natCast.mpr (Nat.le_of_lt hsubLt)
          have h2 := Rat.mul_le_mul_of_nonneg_right h1 T2.R.E_step_blk_nonneg
          have h3 := r_ar (-P.unifiedObj T2.βstar T2.sStar) (Rat.le_trans hObjL (r_al _ h2))
          rw [← Rat.sub_eq_add_neg, Rat.add_comm (P.unifiedObj β0 sInit), Rat.add_assoc,
            ← Rat.sub_eq_add_neg, Rat.add_comm _ (P.unifiedObj β0 sInit - _)] at h3
          exact Rat.le_trans h3 (Rat.le_trans (r_ar _ hObj0) hBudget)
        have hβNear := t2_near_of_obj_le_ident T2 hHeadL.1 hHeadL.2.1 hObjNow
        have hcErr := t2_coord_cJ_err T2.R jF (Nat.le_of_lt hjp) hcn2 hβFin hβBd hrDrift hdotF
          hdotErr hOps.2.2.2.2.1 hProxGood.1
        have hlpErr := t2_elit_lam_err T2.R gF jF hβBd hgwF hgwV hgwPos hsOF hsONN hsOErr
          hCj.1 hCj.2.1 (P.hlamPos jF) (T2.R.hlam jF).1 hOps.2.2.2.2.2.2.2.1 hProxGood.2.2.2.1
        have hlnErr := t2_elit_lam_err T2.R gF jF hβBd hgwF hgwV hgwPos hsOF hsONN hsOErr
          hCj.2.2.1 hCj.2.2.2.1 (P.hlamNeg jF) (T2.R.hlam jF).2 hOps.2.2.2.2.2.2.2.1
          hProxGood.2.2.2.2.1
        dsimp only [newB]; rw [hcJEq, haJEq, hlpEq, hlnEq]
        exact t2_elitist_inactive_prox_eq_zero T2 gF hKind hgwPos jF hjGe hjLt hZero hβNear
          hIdentFp hProxGood.1 hProxGood.2.2.2.1 hProxGood.2.2.2.2.1
          hCj.2.2.2.2.2.2.1 hCj.2.2.2.2.2.2.2 hcErr hlpErr hlnErr
      refine wp_join_same_eb (ts := [f64]) (fun (nb, ()) => nb = newB)
        (fun Jpr hJpr => by
          rw [hloG, hhiG]
          exact elit_ident_prox_wp
            (hcJEq.symm ▸ haJEq.symm ▸ hlpEq.symm ▸ hlnEq.symm ▸ hProxGood)
            (hJpr (newB, ()) rfl))
        (fun _ (nb, ()) hnbEq => ?_)
      dsimp only [Blocks.get] at *; subst hnbEq
      fsteps_straight; rename_i hdiffRel; revert r hdiffRel; intro diff hdiffRel
      rw [holdEq] at hdiffRel
      have hnewEq : newB = vsolvScalarProxStep
          (f64Add dotVal (f64Mul (sb.cn2Ws.getD jF.val 0#64) (betaWsL.getD jF.val 0#64)))
          (f64Add (f64Add (sb.cn2Ws.getD jF.val 0#64) (pb.rhoWs.getD jF.val 0#64)) gw)
          (f64Add (pb.lpWs.getD jF.val 0#64) (f64Mul gw sOther))
          (f64Add (pb.lnWs.getD jF.val 0#64) (f64Mul gw sOther))
          (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64) := by
        dsimp only [newB]; rw [hcJEq, haJEq, hlpEq, hlnEq]
      have hdiffEq : diff = f64Sub newB (betaWsL.getD jF.val 0#64) :=
        floatResultRel_eq_pack_of_res_not_nan hdiffRel (hnewEq.symm ▸ hDiffStep.1)
      have hdiffF : f64IsFinite diff = true := hdiffEq.symm ▸ hnewEq.symm ▸ hDiffStep.2.1
      have hnewF' : f64IsFinite newB = true := hnewEq.symm ▸ hNewF
      have hnewBd' : (f64ValRat newB).abs ≤ T2.R.M_β := by
        have h := tier2Headroom_abs_le hHead' jF
        unfold setCoord at h; simp only [↓reduceIte] at h; rwa [hnewEq]
      have hsGUpd := elitist_sg_update_pure T2.R gF hjGe hjLt hsubLt
        hβBd hsOF hsONN hsOErr1 hsOErr hnewF' hnewBd'
      have hsubStep : j.toNat + 1 - P.g0 gF = (j.toNat - P.g0 gF) + 1 := Nat.sub_add_comm hjGe
      have hcastJ : ((j.toNat + 1 - P.g0 gF : Nat) : Rat) =
          ((j.toNat - P.g0 gF : Nat) : Rat) + 1 := by
        rw [hsubStep, Rat.natCast_add]; rfl
      have hObjNext : P.unifiedObj (setCoord βL jF (f64ValRat newB)) sL' ≤
          P.unifiedObj β0 sInit + ((j.toNat + 1 - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk := by
        rw [hnewEq, hcastJ, Rat.add_mul, Rat.one_mul, ← Rat.add_assoc]
        exact Rat.le_trans hObjStep (r_ar T2.R.E_step_blk hObjL)
      refine wp_join_group (ts := [f64, f64])
        (fun (sG', _, ()) ml' => ∃ betaWs' rWs' : List (BitVec 64),
          betaWs'.length = P.p ∧ rWs'.length = P.n ∧
          ElitIdentMem probPtr stPtr ps pb st sb betaWs' rWs' R ml' ∧
          let β' : RVec P.p := fun c => f64ValRat (betaWs'.getD c.val 0#64)
          (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < j.toNat + 1) →
            betaWs'.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) ∧
          (∀ c : Fin P.p, f64IsFinite (betaWs'.getD c.val 0#64) = true) ∧
          (∀ i : Fin P.n, f64IsFinite (rWs'.getD i.val 0#64) = true) ∧
          (∀ i : Fin P.n,
            (f64ValRat (rWs'.getD i.val 0#64) - P.res β' i).abs ≤
            tier2DriftBound T2.R (j.toNat + 1)) ∧
          f64IsFinite sG' = true ∧ 0 ≤ f64ValRat sG' ∧
          (f64ValRat sG' - P.blockL1 gF β').abs ≤ sgDriftBound T2.R (P.g1 gF - P.g0 gF)
            (j.toNat + 1 - P.g0 gF) ∧
          (∀ k : Fin P.p,
            P.g0 gF ≤ k.val → k.val < j.toNat + 1 → T2.βstar k = 0 → β' k = 0) ∧
          ∃ sN : Fin P.effNg → Rat,
            (∀ g', g' ≠ gF → sN g' = sInit g') ∧
            Tier2Headroom T2.R (P.g1 gF - (j.toNat + 1)) 1 β' sN ∧
            P.unifiedObj β' sN ≤ P.unifiedObj β0 sInit +
              ((j.toNat + 1 - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk)
        (fun _ (sG', md', ()) ml' ⟨b', r', hb', hr', hm', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
          fsteps_straight
          have hst := bv64_step_le_ei hjLtG1 (hg1Eq.symm ▸ hg1p) hpM
          refine ih2 (sG', j + 1, md', ()) ml' (hg1Eq ▸ hst.2.1) ?_
          dsimp only; rw [hst.1]
          exact ⟨Nat.le_trans hjGe (Nat.le_succ _), Nat.succ_le_of_lt hjLt, b', r', hb', hr', hm',
            h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)
        (fun Jif hJif => ?_)
      fsteps_straight
      refine wp_jnz_split (fun hdiffNe => ?_) (fun hdiffF0 => ?_)
      · dsimp only [Arg.val] at hdiffNe
        have hdiffNZ : f64ValRat diff ≠ 0 := fun h0 => by
          have heq := (fcmpLeaf_eq_rat_ne hdiffF f64IsFinite_zero).mp hdiffNe
          rw [f64ValRat_zero] at heq; exact heq h0
        fsteps_straight
        refine wp_elit_ld_st 9 st.pBeta hmL rfl (by decide) rfl ?_; fsteps_straight
        refine wp_elit_st_beta j hmL rfl hjb fun m1 hm1 => ?_; fsteps_straight
        refine wp_elit_ld_st 15 st.pR hm1 rfl (by decide) rfl ?_; fsteps_straight
        refine axpy_elitIdent_wp hAxpy rfl hm1 hVal hjp hrLL fun rWs' m2 hrL' hm2 hFma => ?_
        fsteps_straight
        refine wp_join_same_eb (ts := [f64])
          (fun (sG', ()) => sG' = f64Add sOther (newB &&& 0x7FFFFFFFFFFFFFFF#64))
          (fun Jsg hJsg => by
            fsteps_straight; refine wp_jnz_t hgwGt0 ?_; fsteps_straight
            rename_i hsgRel
            exact hJsg (r, ()) (floatResultRel_eq_pack_of_res_not_nan hsgRel hsGUpd.1))
          (fun _ (sG', ()) hsG'Eq => ?_)
        dsimp only [Blocks.get] at *; subst hsG'Eq
        fsteps_straight
        refine wp_join_same (ts := [f64]) (fun _ => True)
          (fun _ (md', ()) _ => by
            fsteps_straight
            let pk := betaWsL.set jF.val newB
            have hβ'Eq : (fun c : Fin P.p => f64ValRat (pk.getD c.val 0#64)) =
                setCoord βL jF (f64ValRat newB) := by
              funext c; dsimp only [pk]; unfold setCoord; by_cases hc : c = jF
              · subst hc; simp only [↓reduceIte]; rw [getD_set_self betaWsL jF.val newB 0#64 hjb]
              · have hne : c.val ≠ jF.val := fun h => hc (Fin.ext h)
                simp only [hc, ↓reduceIte]; rw [getD_set_ne betaWsL jF.val c.val newB 0#64 hne]
            have hr'Drift : ∀ i : Fin P.n, f64IsFinite (rWs'.getD i.val 0#64) = true ∧
                (f64ValRat (rWs'.getD i.val 0#64) -
                  P.res (fun c => f64ValRat (pk.getD c.val 0#64)) i).abs ≤
                  tier2DriftBound T2.R (j.toNat + 1) := by
              intro i
              have hfma := hFma i (by dsimp only [Arg.val]; rwa [f64IsFinite_fneg]) (hrFin i)
              have hd := hDiffStep.2.2.2 i
              rw [← hnewEq, ← hdiffEq] at hd; simp only [hdiffNZ, ↓reduceIte] at hd
              rw [hβ'Eq, hfma]; exact hd
            refine hJif (f64Add sOther (newB &&& 0x7FFFFFFFFFFFFFFF#64), md', ()) m2
              ⟨pk, rWs', (List.length_set).trans hbLL, hrL', hm2, ?_, ?_,
                fun i => (hr'Drift i).1, fun i => (hr'Drift i).2,
                hsGUpd.2.1, hsGUpd.2.2.1, ?_, ?_, sL',
                fun g' hg' => (hsL'Eq g' hg').trans (hsLEq g' hg'), ?_, ?_⟩
            · intro c hc
              have hne : c.val ≠ jF.val := fun h => hc ⟨h ▸ hjGe, h ▸ Nat.lt_succ_self j.toNat⟩
              rw [getD_set_ne betaWsL jF.val c.val newB 0#64 hne]
              exact hLoc c fun h => hc ⟨h.1, Nat.lt_succ_of_lt h.2⟩
            · intro c; dsimp only [pk]; by_cases hcj : c.val = jF.val
              · rw [hcj, getD_set_self betaWsL jF.val newB 0#64 hjb]; exact hnewF'
              · rw [getD_set_ne betaWsL jF.val c.val newB 0#64 hcj]; exact hβFin c
            · rw [hβ'Eq, hsubStep]; exact hsGUpd.2.2.2
            · intro k hk0 hk1 hkZ
              change (fun c : Fin P.p => f64ValRat (pk.getD c.val 0#64)) k = 0
              rw [hβ'Eq]; unfold setCoord; by_cases hkj : k = jF
              · subst hkj; simp only [↓reduceIte, hNewZero hkZ, f64ValRat_zero]
              · simp only [hkj, ↓reduceIte]
                have hne : k.val ≠ j.toNat := fun h => hkj (Fin.ext h)
                exact hIdentPrev k hk0 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk1) hne) hkZ
            · rw [hβ'Eq, hnewEq]; exact hHead'
            · rw [hβ'Eq]; exact hObjNext)
          (fun Jmd hJmd => by
            fsteps_straight
            refine wp_jnz_split (fun _ => by fsteps_straight; exact hJmd _ trivial)
              (fun _ => by fsteps_straight; exact hJmd _ trivial))
      · change fcmpLeaf .ne .d diff 0#64 = false at hdiffF0
        have hdiffZ : f64ValRat diff = 0 := by
          by_cases hz : f64ValRat diff = 0; · exact hz
          · exfalso
            have hc := (fcmpLeaf_eq_rat_ne hdiffF f64IsFinite_zero).mpr
              (by rw [f64ValRat_zero]; exact hz)
            rw [hc] at hdiffF0; cases hdiffF0
        have hsameV : f64ValRat newB = βL jF :=
          (hnewEq.symm ▸ hDiffStep.2.2.1).mp (hdiffEq ▸ hdiffZ)
        have hβ'Eq : βL = setCoord βL jF (f64ValRat newB) := by
          funext c; unfold setCoord; by_cases hc : c = jF
          · subst hc; simp only [↓reduceIte, hsameV]
          · simp only [hc, ↓reduceIte]
        have hr'Drift : ∀ i : Fin P.n,
            (f64ValRat (rWsL.getD i.val 0#64) - P.res βL i).abs ≤
              tier2DriftBound T2.R (j.toNat + 1) := by
          intro i; have hd := hDiffStep.2.2.2 i
          rw [← hnewEq, ← hdiffEq] at hd; simp only [hdiffZ, ↓reduceIte] at hd
          rw [hβ'Eq]; exact hd.2
        fsteps_straight
        refine hJif (sG2, maxDiff, ()) ml
          ⟨betaWsL, rWsL, hbLL, hrLL, hmL,
            fun c hc => hLoc c fun h => hc ⟨h.1, Nat.lt_succ_of_lt h.2⟩,
            hβFin, hrFin, hr'Drift, hsG2F, hsG2NN,
            Rat.le_trans hsG2Err (sgDriftBound_mono T2.R (Nat.sub_le_sub_right (Nat.le_succ _) _)),
            ?_, sL', fun g' hg' => (hsL'Eq g' hg').trans (hsLEq g' hg'), ?_, ?_⟩
        · intro k hk0 hk1 hkZ; by_cases hkj : k = jF
          · subst hkj; change βL jF = 0; rw [← hsameV, hNewZero hkZ, f64ValRat_zero]
          · have hne : k.val ≠ j.toNat := fun h => hkj (Fin.ext h)
            exact hIdentPrev k hk0 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk1) hne) hkZ
        · change Tier2Headroom T2.R (P.g1 gF - (j.toNat + 1)) 1 βL sL'
          rw [hβ'Eq, hnewEq]; exact hHead'
        · change P.unifiedObj βL sL' ≤ _; rw [hβ'Eq]; exact hObjNext
  · have hjEq : j.toNat = P.g1 gF := hg1Eq ▸ eq_of_le_of_not_ult (hg1Eq.symm ▸ hjLe) hjGeB
    fsteps_straight
    rw [hjEq] at hLoc hrDrift hIdentPrev hHeadL hObjL
    exact hQ.unbox maxDiff betaWsL rWsL ml hbLL hrLL hmL hLoc hβFin hHeadL.1 hrFin hrDrift
      hIdentPrev ⟨sL, hHeadL.2.1, hsLEq, hObjL⟩

/-- **Tier-2 Inactive-Zero Identification WP for `bwen_vsolv_update_group_elitist` (`<= std3`,
zero `maxHeartbeats` overrides).** -/
public theorem bwen_vsolv_update_group_elitist_ident_wp (Γ : Env)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec) :
    ∀ xs m Q X, bwenVsolvUpdateGroupElitistIdentSpec xs m Q X →
      Func.wp Γ bwen_vsolv_update_group_elitist_body xs m Q X := by
  rintro ⟨probPtr, stPtr, g, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, st, sb, R, hg, sInit, ε0, hm, hVal, hWf,
      hKind, hgwPos, hcn2, hβ0Fin, hr0Fin, hr0Drift, hHead0, hε0NN, hObj0, hBudget, hIdentFp, hQ⟩
  unfold Func.wp bwen_vsolv_update_group_elitist_body; dsimp only
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hpM := P.hp.2
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hngPos := T2.hngPos; have hPng := hVal.2.2.1
  have hngNe : ps.nGroups ≠ 0#64 := fun h => by
    have h0 : ps.nGroups.toNat = 0 := by rw [h]; rfl
    exact Nat.ne_of_gt hngPos (hPng.symm.trans h0)
  have hngEqF : (ps.nGroups == 0#64) = false := beq_eq_false_iff_ne.mpr hngNe
  rcases hWf with ⟨hbL, hthL, hscL, hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hQBox : BoxP _ := ⟨fun md b' r' ml hb' hr' hm' h1 h2 h3 h4 h5 h6 h7 =>
    hQ md { sb with betaWs := b', rWs := r' } ml rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨hb', hthL, hscL, hcn2L, hcnhL, hgfL, hr', hw2nL, hbpL, hbtL, hrtL⟩ hm' h1 h2 h3 h4 h5 h6 h7⟩
  clear hQ
  have hm0 : ElitIdentMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs R mem := hm
  clear hm
  have hLens := valid_grp_lens hVal hg hngNe
  have hGpos := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hngPos).2 gF
  have hgPtr0 : g.toNat < pb.gPtrWs.length := hLens.2.1
  have hgPtr1 : (g + 1).toNat < pb.gPtrWs.length := hLens.2.2.2.2.2.1.symm ▸ hLens.2.2.1
  have hgKind0 : g.toNat < pb.gKindWs.length := hLens.2.2.2.1
  have hgW0 : g.toNat < pb.gWws.length := hLens.2.2.2.2.1
  fsteps_straight
  refine wp_elit_ld_prob 0 ps.n hm0 (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
    (fun Jg0 hJg0 => by
      fsteps_straight
      refine wp_elit_ld_prob 2 ps.nGroups hm0 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_jnz_f hngEqF ?_; fsteps_straight
      refine wp_elit_ld_prob 10 ps.pGroupPtr hm0 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_elit_ld_gPtr g hm0 hngNe rfl hgPtr0 ?_; fsteps_straight
      refine hJg0 _ ?_
      rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgPtr0 rfl]
      exact hLens.2.2.2.2.2.2.1)
    (fun _ (g0, ()) hg0 => ?_)
  dsimp only [Blocks.get] at *
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
    (fun Jg1 hJg1 => by
      fsteps_straight
      refine wp_elit_ld_prob 2 ps.nGroups hm0 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_jnz_f hngEqF ?_; fsteps_straight
      refine wp_elit_ld_prob 10 ps.pGroupPtr hm0 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_elit_ld_gPtr (g + 1) hm0 hngNe rfl hgPtr1 ?_; fsteps_straight
      refine hJg1 _ ?_
      rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgPtr1 hLens.2.2.2.2.2.1]
      exact hLens.2.2.2.2.2.2.2)
    (fun _ (g1, ()) hg1 => ?_)
  dsimp only [Blocks.get] at *
  refine wp_join_same_eb (ts := [i32]) (fun xs => xs.1 ≠ 0#32)
    (fun Jkd hJkd => by
      fsteps_straight
      refine wp_elit_ld_prob 2 ps.nGroups hm0 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_jnz_f hngEqF ?_; fsteps_straight
      refine wp_elit_ld_prob 11 ps.pGroupKind hm0 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_elit_ld_gKind g hm0 hngNe rfl hgKind0 ?_; fsteps_straight
      refine hJkd _ fun h0 => ?_
      dsimp only at h0
      have hkd := hGpos.1
      rw [getElem_eq_getD pb.gKindWs 0#32 hgKind0 rfl] at h0
      rw [h0, hKind] at hkd; simp [decodeBlockKind] at hkd)
    (fun _ (kd, ()) hkdNe => ?_)
  dsimp only [Blocks.get] at *
  refine wp_join_same_eb (ts := [f64]) (fun xs =>
    f64IsFinite xs.1 = true ∧ f64ValRat xs.1 = P.gWeight gF)
    (fun Jgw hJgw => by
      fsteps_straight
      refine wp_jnz_f (beq_eq_false_iff_ne.mpr hkdNe) ?_; fsteps_straight
      refine wp_join_same_eb (ts := [f64]) (fun xs =>
        f64IsFinite xs.1 = true ∧ f64ValRat xs.1 = P.gWeight gF)
        (fun Jgw2 hJgw2 => by
          fsteps_straight
          refine wp_elit_ld_prob 2 ps.nGroups hm0 rfl (by decide) rfl ?_; fsteps_straight
          refine wp_jnz_f hngEqF ?_; fsteps_straight
          refine wp_elit_ld_prob 12 ps.pGroupW hm0 rfl (by decide) rfl ?_; fsteps_straight
          refine wp_elit_ld_gW g hm0 hngNe rfl hgW0 ?_; fsteps_straight
          refine hJgw2 _ ?_; dsimp only
          rw [getElem_eq_getD pb.gWws 0#64 hgW0 rfl]; exact hGpos.2)
        (fun _ (gw, ()) hgw => by dsimp only [Blocks.get] at *; fsteps_straight; exact hJgw _ hgw))
    (fun _ (gw, ()) ⟨hgwF, hgwV⟩ => ?_)
  dsimp only [Blocks.get] at *
  have hgwGt0 : fcmpLeaf .gt .d gw 0#64 = true :=
    (fcmpLeaf_gt_zero_iff hgwF).mpr (hgwV.symm ▸ hgwPos)
  have hβ0Bd : ∀ c : Fin P.p, (f64ValRat (sb.betaWs.getD c.val 0#64)).abs ≤ T2.R.M_β :=
    fun c => tier2Headroom_abs_le hHead0 c
  refine wp_join_same_eb (ts := [f64, i64])
    (fun (sG, _, ()) => f64IsFinite sG = true ∧ 0 ≤ f64ValRat sG ∧
      (f64ValRat sG - P.blockL1 gF (fun c => f64ValRat (sb.betaWs.getD c.val 0#64))).abs ≤
        sgDriftBound T2.R (P.g1 gF - P.g0 gF) 0)
    (fun Jsg1 hJsg1 => ?_) (fun _ (sG, _, ()) ⟨hsGF, hsGNN, hsGErr⟩ => ?_)
  · fsteps_straight
    refine wp_jnz_t hgwGt0 ?_; fsteps_straight
    refine wp_loop_inv_same (ts := [f64, i64])
      (fun (sG1, j, ()) => P.g0 gF ≤ j.toNat ∧ j.toNat ≤ P.g1 gF ∧
        f64IsFinite sG1 = true ∧ 0 ≤ f64ValRat sG1 ∧
        (f64ValRat sG1 - rangeSum (P.g0 gF) j.toNat (fun c : Fin P.p =>
          (f64ValRat (sb.betaWs.getD c.val 0#64)).abs)).abs ≤
          (ratPow (1 + u64) (j.toNat - P.g0 gF) - 1) *
            (((j.toNat - P.g0 gF : Nat) : Rat) * T2.R.M_β))
      (fun (_, j, ()) => P.g1 gF - j.toNat)
      (fun J1 hJ1 => by
        fsteps_straight
        refine hJ1 (0#64, g0, ()) ⟨hg0 ▸ Nat.le_refl _, hg0.symm ▸ Nat.le_of_lt hg01,
          f64IsFinite_zero, by rw [f64ValRat_zero]; decide, ?_⟩
        rw [hg0, Nat.sub_self, ratPow_zero, rangeSum_empty, f64ValRat_zero,
          Rat.sub_self, show (0 : Rat).abs = 0 by decide, show ((0 : Nat) : Rat) = 0 from rfl,
          Rat.zero_mul, Rat.mul_zero]
        exact Rat.le_refl)
      (fun J1 (sG1, j, ()) ⟨hjGe, hjLe, hf1, hnn1, he1⟩ ih1 => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLtG1 : j.toNat < g1.toNat := decide_eq_true_iff.mp hjLtB
      have hjLt : j.toNat < P.g1 gF := hg1 ▸ hjLtG1
      have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
      have hjb0 : j.toNat < sb.betaWs.length := hbL.symm ▸ hjp
      fsteps_straight
      refine wp_elit_ld_st 9 st.pBeta hm0 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_elit_ld_beta j hm0 rfl hjb0 ?_; fsteps_straight
      rename_i haddRel
      have hbG : sb.betaWs[j.toNat]'hjb0 = sb.betaWs.getD j.toNat 0#64 :=
        getElem_eq_getD sb.betaWs 0#64 hjb0 rfl
      have hst := elitist_loop1_step_pure T2.R (g0 := P.g0 gF) (j := j.toNat)
        (k := j.toNat - P.g0 gF) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjp) hjp
        (Nat.add_sub_of_le hjGe) hβ0Bd hf1 hnn1 he1 (hβ0Fin ⟨j.toNat, hjp⟩) rfl
      rw [hbG] at haddRel
      have hsG1'Eq := floatResultRel_eq_pack_of_res_not_nan haddRel hst.1
      have hbv := bv64_step_le_ei hjLtG1 (hg1.symm ▸ hg1p) hpM
      refine ih1 (r, j + 1, ()) (hg1 ▸ hbv.2.1) ?_
      dsimp only
      rw [hbv.1, hsG1'Eq, Nat.sub_add_comm hjGe]
      exact ⟨Nat.le_trans hjGe (Nat.le_succ _), Nat.succ_le_of_lt hjLt, hst.2⟩
    · have hjEq : j.toNat = P.g1 gF := hg1 ▸ eq_of_le_of_not_ult (hg1.symm ▸ hjLe) hjGeB
      fsteps_straight
      rw [hjEq] at he1
      exact hJsg1 (sG1, j, ()) ⟨hf1, hnn1,
        Rat.le_trans he1 (elitist_loop1_to_sgDrift T2.R (P.blockSize_le_p gF))⟩
  · dsimp only [Blocks.get] at *
    exact elit_ident_loop2_wp T2 gF hDot hAxpy hVal hbL hrL hcn2L hg0 hg1 hKind hgwPos hgwF hgwV
      hcn2 hβ0Fin hr0Fin hr0Drift hHead0 hε0NN hObj0 hBudget hIdentFp hsGF hsGNN hsGErr hm0 hQBox

#assert_std3 t2_coord_cJ_err
#assert_std3 bwen_vsolv_update_group_elitist_ident_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2ElitIdentWp
