/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `NumOpt.Proofs.Checker.CertScreen`: Verified Gap-Safe Screening (`bwen_cert_screen_wp`)

Proves `bwen_cert_screen_wp` against `bwenCertScreenSpec` (`<= std3`, zero `sorry`/`admit`/`axiom`):
1. Preserves `out'.{D_lo, P_hi, gap_hi, rad_hi, certified, errCode} = out0.*` and writes
   `out'.screenedCount = cnt` across all paths (including the early-exit path and all three
   block kinds `BWEN`, `GROUP_SGL`, `ELITIST`).
2. Proves full **Tier-1 Gap-Safe screening soundness** (`ScreenFlagsSound`): whenever all blocks
   have `gKind = .bwen ∨ gWeight = 0`, bounds are finite, `βstar` is a global minimizer of
   `B := P.toBwenProblem ...`, `‖B.res βstar - θ‖₂² ≤ rad_hi²`, and `col_norm_hi[j] ≥ ‖X_j‖₂`,
   every coordinate screened to `ZERO` / `LO` / `HI` satisfies `βstar j = 0` / `B.lo j` / `B.hi j`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.CertScreen

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Tier-1 KKT & Dual-Sphere Screening Lemmas -/

private theorem bwen_minimizer_coord_fix {n p : Nat} (B : BwenProblem n p) {βstar : RVec p}
    (hstar : B.BoxFeas βstar) (hmin : ∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) (j : Fin p) :
    B.coordTarget βstar j = βstar j := by
  have hgain0 : B.coordGain βstar j = 0 := by
    have h1 := B.coordGain_nonneg hstar j
    have h2 : B.obj βstar ≤ B.obj (setCoord βstar j (B.coordTarget βstar j)) :=
      hmin _ (B.setCoord_boxFeas hstar j (B.coordTarget_boxFeas βstar j))
    unfold BwenProblem.coordGain at h1 ⊢; grind
  have hq := B.coordGain_ge_half_quad hstar j
  rw [hgain0] at hq
  have hsq0 : ratSq (B.coordTarget βstar j - βstar j) = 0 := by
    have hnn := ratSq_nonneg (B.coordTarget βstar j - βstar j)
    by_cases hz : ratSq (B.coordTarget βstar j - βstar j) = 0
    · exact hz
    · have hmul := rat_mul_pos (rat_div_pos (B.curv_pos j) (by decide : (0 : Rat) < 2))
        (by grind : 0 < ratSq (B.coordTarget βstar j - βstar j))
      grind
  have := (ratSq_eq_zero_iff _).mp hsq0; grind

/-- Rule 1 (Zero screening): `0 ∈ [lo_j, hi_j]`, `(corr < lamPos ∨ hi ≤ 0)`,
`(-lamNeg < corr ∨ 0 ≤ lo)` implies `βstar j = 0`. -/
private theorem tier1_screen_zero {n p : Nat} (B : BwenProblem n p) {βstar : RVec p}
    (hstar : B.BoxFeas βstar) (hmin : ∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) (j : Fin p)
    (hlo0 : B.lo j ≤ 0) (hhi0 : 0 ≤ B.hi j)
    (hpos : B.corr βstar j < B.lamPos j ∨ B.hi j ≤ 0)
    (hneg : -B.lamNeg j < B.corr βstar j ∨ 0 ≤ B.lo j) :
    βstar j = 0 := by
  have hfix := bwen_minimizer_coord_fix B hstar hmin j
  have hcurv := B.curv_pos j
  let g := B.colSq j * βstar j + B.corr βstar j
  let s := ratSoftAsym (B.lamPos j) (B.lamNeg j) g
  have hcl : βstar j = ratClamp (B.lo j) (B.hi j) (s / B.curv j) := hfix.symm
  by_cases hgt : 0 < βstar j
  · have hcorr_lt : B.corr βstar j < B.lamPos j := by
      rcases hpos with h | h
      · exact h
      · have := (hstar j).2; grind
    have hle_u : βstar j ≤ s / B.curv j := by
      unfold ratClamp at hcl; split at hcl
      · grind
      · split at hcl <;> grind
    have hs_pos : 0 < s := by
      have hmul := rat_mul_pos (by grind : 0 < s / B.curv j) hcurv
      have hne : B.curv j ≠ 0 := by grind
      grind
    have hg_gt : B.lamPos j < g := by
      dsimp only [s] at hs_pos; unfold ratSoftAsym at hs_pos
      split at hs_pos
      · assumption
      · split at hs_pos <;> grind
    have hsoft : s = g - B.lamPos j := by dsimp only [s]; unfold ratSoftAsym; simp [hg_gt]
    rw [hsoft, rat_le_div_iff hcurv] at hle_u
    have hrho_b : 0 ≤ B.rho j * βstar j := Rat.mul_nonneg (B.hrho j) (Rat.le_of_lt hgt)
    dsimp only [g] at hle_u; unfold BwenProblem.curv at hle_u; grind
  · by_cases hlt : βstar j < 0
    · have hcorr_gt : -B.lamNeg j < B.corr βstar j := by
        rcases hneg with h | h
        · exact h
        · have := (hstar j).1; grind
      have hge_u : s / B.curv j ≤ βstar j := by
        unfold ratClamp at hcl; split at hcl
        · grind
        · split at hcl <;> grind
      have hs_neg : s < 0 := by
        have hmul := rat_mul_pos (by grind : 0 < -(s / B.curv j)) hcurv
        have hne : B.curv j ≠ 0 := by grind
        have heq : (-(s / B.curv j)) * B.curv j = -s := by grind
        grind
      have hg_lt : g < -B.lamNeg j := by
        dsimp only [s] at hs_neg; unfold ratSoftAsym at hs_neg
        split at hs_neg
        · grind
        · split at hs_neg <;> grind
      have hsoft : s = g + B.lamNeg j := by
        dsimp only [s]; unfold ratSoftAsym
        have hnot : ¬(B.lamPos j < g) := by have := B.hlam j; grind
        simp [hnot, hg_lt]
      rw [hsoft, rat_div_le_iff hcurv] at hge_u
      have hrho_b : 0 ≤ B.rho j * (-βstar j) := Rat.mul_nonneg (B.hrho j) (by grind)
      dsimp only [g] at hge_u; unfold BwenProblem.curv at hge_u; grind
    · grind

/-- Rule 2 (Lower box saturation): `corr < (if 0 ≤ lo_j then lamPos else -lamNeg) + rho_j * lo_j`
implies `βstar j = B.lo j`. -/
private theorem tier1_screen_lo {n p : Nat} (B : BwenProblem n p) {βstar : RVec p}
    (hstar : B.BoxFeas βstar) (hmin : ∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) (j : Fin p)
    (hlt : B.corr βstar j < (if 0 ≤ B.lo j then B.lamPos j else -B.lamNeg j) + B.rho j * B.lo j) :
    βstar j = B.lo j := by
  have hfix := bwen_minimizer_coord_fix B hstar hmin j
  have hcurv := B.curv_pos j
  let g := B.colSq j * βstar j + B.corr βstar j
  let s := ratSoftAsym (B.lamPos j) (B.lamNeg j) g
  have hcl : βstar j = ratClamp (B.lo j) (B.hi j) (s / B.curv j) := hfix.symm
  by_cases hgt : B.lo j < βstar j
  · exfalso
    have hle_u : βstar j ≤ s / B.curv j := by
      unfold ratClamp at hcl; split at hcl
      · grind
      · split at hcl <;> grind
    rw [rat_le_div_iff hcurv] at hle_u
    have hrho_le : B.rho j * B.lo j ≤ B.rho j * βstar j :=
      Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hgt) (B.hrho j)
    by_cases hlo0 : 0 ≤ B.lo j
    · simp only [hlo0, ↓reduceIte] at hlt
      have hb_pos : 0 < βstar j := by grind
      have hs_pos : 0 < s := by
        have := rat_mul_pos hb_pos hcurv; grind
      have hg_gt : B.lamPos j < g := by
        dsimp only [s] at hs_pos; unfold ratSoftAsym at hs_pos
        split at hs_pos
        · assumption
        · split at hs_pos <;> grind
      have hsoft : s = g - B.lamPos j := by dsimp only [s]; unfold ratSoftAsym; simp [hg_gt]
      rw [hsoft] at hle_u
      dsimp only [g] at hle_u; unfold BwenProblem.curv at hle_u; grind
    · simp only [hlo0, ↓reduceIte] at hlt
      have hsoft_le : s ≤ g + B.lamNeg j := by
        dsimp only [s]; unfold ratSoftAsym; have := B.hlam j
        split
        · grind
        · split <;> grind
      dsimp only [g] at hsoft_le; unfold BwenProblem.curv at hle_u; grind
  · have := (hstar j).1; grind

/-- Rule 3 (Upper box saturation): `(if hi_j ≤ 0 then -lamNeg else lamPos) + rho_j * hi_j < corr`
implies `βstar j = B.hi j`. -/
private theorem tier1_screen_hi {n p : Nat} (B : BwenProblem n p) {βstar : RVec p}
    (hstar : B.BoxFeas βstar) (hmin : ∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) (j : Fin p)
    (hgt : (if B.hi j ≤ 0 then -B.lamNeg j else B.lamPos j) + B.rho j * B.hi j < B.corr βstar j) :
    βstar j = B.hi j := by
  have hfix := bwen_minimizer_coord_fix B hstar hmin j
  have hcurv := B.curv_pos j
  let g := B.colSq j * βstar j + B.corr βstar j
  let s := ratSoftAsym (B.lamPos j) (B.lamNeg j) g
  have hcl : βstar j = ratClamp (B.lo j) (B.hi j) (s / B.curv j) := hfix.symm
  by_cases hlt : βstar j < B.hi j
  · exfalso
    have hge_u : s / B.curv j ≤ βstar j := by
      unfold ratClamp at hcl; split at hcl
      · grind
      · split at hcl <;> grind
    rw [rat_div_le_iff hcurv] at hge_u
    have hrho_le : B.rho j * βstar j ≤ B.rho j * B.hi j :=
      Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) (B.hrho j)
    by_cases hhi0 : B.hi j ≤ 0
    · simp only [hhi0, ↓reduceIte] at hgt
      have hb_neg : βstar j < 0 := by grind
      have hs_neg : s < 0 := by
        have := rat_mul_pos (by grind : 0 < -βstar j) hcurv; grind
      have hg_lt : g < -B.lamNeg j := by
        dsimp only [s] at hs_neg; unfold ratSoftAsym at hs_neg
        split at hs_neg
        · grind
        · split at hs_neg <;> grind
      have hsoft : s = g + B.lamNeg j := by
        dsimp only [s]; unfold ratSoftAsym
        have hnot : ¬(B.lamPos j < g) := by have := B.hlam j; grind
        simp [hnot, hg_lt]
      rw [hsoft] at hge_u
      dsimp only [g] at hge_u; unfold BwenProblem.curv at hge_u; grind
    · simp only [hhi0, ↓reduceIte] at hgt
      have hsoft_ge : g - B.lamPos j ≤ s := by
        dsimp only [s]; unfold ratSoftAsym; have := B.hlam j
        split
        · exact Rat.le_refl
        · split <;> grind
      dsimp only [g] at hsoft_ge; unfold BwenProblem.curv at hge_u; grind
  · have := (hstar j).2; grind

/-- Dual-sphere correlation bracket: from `tmpLo ≤ X_jᵀ θ ≤ tmpHi`, `‖res(β*) - θ‖₂² ≤ rad²`,
`‖X_j‖₂² ≤ cn²`, `cn * rad ≤ delta`, `vlo ≤ tmpLo - delta`, `tmpHi + delta ≤ vhi`, deduce
`vlo ≤ B.corr βstar j ≤ vhi`. -/
private theorem corr_bracket_of_sphere {n p : Nat} (B : BwenProblem n p)
    {βstar : RVec p} {θ : RVec n} (j : Fin p)
    {tmpLo tmpHi cn rad delta vlo vhi : Rat}
    (hcn0 : 0 ≤ cn) (hcnSq : B.colSq j ≤ ratSq cn)
    (hrad0 : 0 ≤ rad) (hsph : normSq (vecSub (B.res βstar) θ) ≤ ratSq rad)
    (hdotLo : tmpLo ≤ B.xtVec θ j) (hdotHi : B.xtVec θ j ≤ tmpHi)
    (hdel : cn * rad ≤ delta)
    (hvlo : vlo ≤ tmpLo - delta) (hvhi : tmpHi + delta ≤ vhi) :
    vlo ≤ B.corr βstar j ∧ B.corr βstar j ≤ vhi := by
  have hcs := cauchy_schwarz_sq (B.col j) (vecSub (B.res βstar) θ)
  have hdiff_eq : dot (B.col j) (vecSub (B.res βstar) θ) = B.corr βstar j - B.xtVec θ j := by
    unfold BwenProblem.corr BwenProblem.xtVec dot vecSub
    rw [← finSum_sub]
    exact finSum_congr fun i => by grind
  rw [hdiff_eq] at hcs
  have hsq_le : ratSq (B.corr βstar j - B.xtVec θ j).abs ≤ ratSq (cn * rad) := by
    rw [rat_abs_sq]
    have h1 := Rat.mul_le_mul_of_nonneg_right hcnSq (normSq_nonneg (vecSub (B.res βstar) θ))
    have h2 := Rat.mul_le_mul_of_nonneg_left hsph (ratSq_nonneg cn)
    have h3 : ratSq cn * ratSq rad = ratSq (cn * rad) := by unfold ratSq; grind
    unfold BwenProblem.colSq at h1; grind
  have habs : (B.corr βstar j - B.xtVec θ j).abs ≤ cn * rad :=
    rat_le_of_ratSq_le_of_nonneg (rat_abs_nonneg _) (Rat.mul_nonneg hcn0 hrad0) hsq_le
  have hle1 := rat_le_abs (B.corr βstar j - B.xtVec θ j)
  have hle2 := rat_neg_le_abs (B.corr βstar j - B.xtVec θ j)
  grind

private theorem decodeLoBound_some_some {w : BitVec 64} {v : Rat}
    (h : decodeLoBound w = some (some v)) : f64IsFinite w = true ∧ f64ValRat w = v := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h

private theorem decodeHiBound_some_some {w : BitVec 64} {v : Rat}
    (h : decodeHiBound w = some (some v)) : f64IsFinite w = true ∧ f64ValRat w = v := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h

private theorem not_tier1_of_non_bwen {P : UnifiedProb} (gF : Fin P.effNg)
    {kd : BitVec 32} {gw : BitVec 64}
    (hkd : (P.ng = 0 → kd = 0#32) ∧ (P.ng > 0 → decodeBlockKind kd.toNat = some (P.gKind gF)))
    (hgw : f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight gF)
    (hkdNe : kd ≠ 0#32) (hgwNe : fcmpLeaf .eq .d gw 0#64 = false) :
    ¬(∀ g' : Fin P.effNg, P.gKind g' = .bwen ∨ P.gWeight g' = 0) := by
  intro hbwen
  have hPpos : P.ng > 0 := by
    by_cases h0 : P.ng = 0
    · exact absurd (hkd.1 h0) hkdNe
    · omega
  have hdec := hkd.2 hPpos
  have hkdNat : kd.toNat ≠ 0 := fun h => hkdNe (BitVec.eq_of_toNat_eq h)
  rcases hbwen gF with hk | hw
  · rw [hk] at hdec
    unfold decodeBlockKind at hdec
    match h : kd.toNat with
    | 0 => exact hkdNat h
    | 1 => rw [h] at hdec; cases hdec
    | 2 => rw [h] at hdec; cases hdec
    | _ + 3 => rw [h] at hdec; cases hdec
  · have heq := (fcmpLeaf_eq_zero_iff hgw.1).mpr (hgw.2.trans hw)
    rw [heq] at hgwNe; cases hgwNe

/-! ## 2. Spatial Invariants, `ScreenInv`, & Reusable Call/Framing Helpers -/

private abbrev ScreenMem (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64))
    (colNormPtr : BitVec 64) (colNormWs : List (BitVec 64))
    (screenPtr : BitVec 64) (scrBs : List (BitVec 8))
    (outPtr : BitVec 64) (out : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
    array (t := i8) screenPtr scrBs ⋆ BwenCertOutMem outPtr out ⋆ R

private def OutPreserved (out0 out : BwenCertOutStruct) : Prop :=
  out.D_lo = out0.D_lo ∧ out.P_hi = out0.P_hi ∧ out.gap_hi = out0.gap_hi ∧
  out.rad_hi = out0.rad_hi ∧ out.certified = out0.certified ∧
  out.errCode = out0.errCode

private def Tier1Ctx (P : UnifiedProb) (thetaWs colNormWs : List (BitVec 64))
    (radHi : BitVec 64) (scrBs0 : List (BitVec 8))
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (βstar : RVec P.p) : Prop :=
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  (∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) ∧
  B.BoxFeas βstar ∧ (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) ∧
  (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
  f64IsFinite radHi = true ∧ 0 ≤ f64ValRat radHi ∧
  normSq (vecSub (B.res βstar) θ) ≤ ratSq (f64ValRat radHi) ∧
  (∀ j : Fin P.p,
    f64IsFinite (colNormWs.getD j.val 0#64) = true ∧
    0 ≤ f64ValRat (colNormWs.getD j.val 0#64) ∧
    B.colSq j ≤ ratSq (f64ValRat (colNormWs.getD j.val 0#64))) ∧
  ScreenFlagsSound B βstar scrBs0

private def ScreenInv (P : UnifiedProb) (thetaWs colNormWs : List (BitVec 64))
    (radHi : BitVec 64) (scrBs0 scrBs : List (BitVec 8)) : Prop :=
  scrBs.length = P.p ∧
  ∀ loVal hiVal hlo hhi hcurv βstar,
    Tier1Ctx P thetaWs colNormWs radHi scrBs0 loVal hiVal hlo hhi hcurv βstar →
    ScreenFlagsSound (P.toBwenProblem loVal hiVal hlo hhi hcurv) βstar scrBs

private def ScreenState (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (P : UnifiedProb) (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64))
    (colNormPtr : BitVec 64) (colNormWs : List (BitVec 64))
    (screenPtr : BitVec 64) (scrBs0 : List (BitVec 8))
    (outPtr : BitVec 64) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop)
    (ml : Mem 64) : Prop :=
  ∃ (scrBs : List (BitVec 8)) (out : BwenCertOutStruct),
    ScreenInv P thetaWs colNormWs out0.rad_hi scrBs0 scrBs ∧
    OutPreserved out0 out ∧
    ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr out R ml

private def MemSafeState (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (P : UnifiedProb) (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64))
    (colNormPtr : BitVec 64) (colNormWs : List (BitVec 64))
    (screenPtr : BitVec 64) (outPtr : BitVec 64) (out0 : BwenCertOutStruct)
    (R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ (scrBs : List (BitVec 8)) (out : BwenCertOutStruct),
    scrBs.length = P.p ∧
    OutPreserved out0 out ∧
    ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr out R ml

private theorem screenInv_refl (P : UnifiedProb) (thetaWs colNormWs : List (BitVec 64))
    (radHi : BitVec 64) (scrBs : List (BitVec 8)) (hL : scrBs.length = P.p) :
    ScreenInv P thetaWs colNormWs radHi scrBs scrBs :=
  ⟨hL, fun _ _ _ _ _ _ h => h.2.2.2.2.2.2.2.2⟩

private theorem screenInv_set {P : UnifiedProb} {thetaWs colNormWs : List (BitVec 64)}
    {radHi : BitVec 64} {scrBs0 scrBs : List (BitVec 8)}
    (hInv : ScreenInv P thetaWs colNormWs radHi scrBs0 scrBs)
    (j : Fin P.p) (code : BitVec 8)
    (hcode : ∀ loVal hiVal hlo hhi hcurv βstar,
      Tier1Ctx P thetaWs colNormWs radHi scrBs0 loVal hiVal hlo hhi hcurv βstar →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      (code = bwenScreenZero → βstar j = 0) ∧
      (code = bwenScreenLo → βstar j = B.lo j) ∧
      (code = bwenScreenHi → βstar j = B.hi j)) :
    ScreenInv P thetaWs colNormWs radHi scrBs0 (scrBs.set j.val code) := by
  refine ⟨by rw [List.length_set]; exact hInv.1, fun loVal hiVal hlo hhi hcurv βstar hctx => ?_⟩
  intro k
  by_cases hkj : k.val = j.val
  · have hkeq : k = j := Fin.ext hkj
    subst hkeq
    rw [getD_set_self scrBs k.val code 0#8 (by rw [hInv.1]; exact k.isLt)]
    exact hcode loVal hiVal hlo hhi hcurv βstar hctx
  · rw [getD_set_ne scrBs j.val k.val code 0#8 hkj]
    exact hInv.2 loVal hiVal hlo hhi hcurv βstar hctx k

private theorem screenState_of_memSafe_not_tier1 {probPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {thetaPtr : BitVec 64} {thetaWs : List (BitVec 64)}
    {colNormPtr : BitVec 64} {colNormWs : List (BitVec 64)}
    {screenPtr : BitVec 64} {scrBs0 : List (BitVec 8)}
    {outPtr : BitVec 64} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {ml : Mem 64}
    (hNot : ¬(∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0))
    (hms : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R ml) :
    ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R ml := by
  obtain ⟨scrBs, out, hL, hOut, hm⟩ := hms
  exact ⟨scrBs, out, ⟨hL, fun _ _ _ _ _ _ hctx => absurd hctx.1 hNot⟩, hOut, hm⟩

private theorem memSafeState_of_screenState {probPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {thetaPtr : BitVec 64} {thetaWs : List (BitVec 64)}
    {colNormPtr : BitVec 64} {colNormWs : List (BitVec 64)}
    {screenPtr : BitVec 64} {scrBs0 : List (BitVec 8)}
    {outPtr : BitVec 64} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {ml : Mem 64}
    (hs : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R ml) :
    MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R ml := by
  obtain ⟨scrBs, out, hInv, hOut, hm⟩ := hs
  exact ⟨scrBs, out, hInv.1, hOut, hm⟩

private theorem bwenCertOutMem_tmp_split (outPtr : BitVec 64) (out : BwenCertOutStruct) :
    BwenCertOutMem outPtr out =
      (cell64 (outPtr + 32#64) out.tmp_lo ⋆ cell64 (outPtr + 40#64) out.tmp_hi ⋆
        (array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
         array64 (outPtr + 48#64) [out.certified, out.screenedCount, out.errCode])) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords
  rw [array64_split_at outPtr _ 4 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  rw [show (BitVec.ofNat 64 (8 * 4)) = 32#64 from rfl]
  rw [array64_split_at (outPtr + 32#64) _ 2 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  rw [BitVec.add_assoc, show (32#64 : BitVec 64) + BitVec.ofNat 64 (8 * 2) = 48#64 from rfl]
  rw [array64_split_at (outPtr + 32#64) _ 1 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  rw [BitVec.add_assoc, show (32#64 : BitVec 64) + BitVec.ofNat 64 (8 * 1) = 40#64 from rfl]
  simp only [array64, sep_emp]
  ac_rfl

private theorem probMem_has_col {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hVal : ValidatedProb ps pb P) (j : BitVec 64) (hj : j.toNat < P.p)
    (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64)
      ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  have hnM := P.hn.2; have hpM := P.hp.2; unfold bwenMaxDim at hnM hpM
  have hPn := hVal.1; have hxL := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hjn_lt : j.toNat * P.n + P.n ≤ pb.xWs.length := by
    rw [hxL]
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1; exact h1
  have hjn_small : j.toNat * P.n < 2 ^ 58 := by
    have : j.toNat * P.n ≤ 1048576 * 1048576 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hptr : ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [hptr]
  unfold ProbMem at hm
  have hsplit : array64 ps.pX pb.xWs =
      (array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
        array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)))
          ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆
        array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) + BitVec.ofNat 64 (8 * P.n))
          ((pb.xWs.drop (j.toNat * P.n)).drop P.n)) := by
    rw [array64_split_at ps.pX pb.xWs (j.toNat * P.n) (by omega),
      array64_split_at _ (pb.xWs.drop (j.toNat * P.n)) P.n (by simp; omega)]
    ac_rfl
  rw [hsplit] at hm
  exact ⟨BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) + BitVec.ofNat 64 (8 * P.n))
      ((pb.xWs.drop (j.toNat * P.n)).drop P.n) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R,
    sep_cast hm (by ac_rfl)⟩

/-- One-shot `iv_dot_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi)` caller on
`ScreenMem`: preserves `ScreenMem` (updating only `tmp_lo, tmp_hi`) and delivers the exact
rational bracket around `P.xtVec θ j`! -/
private theorem wp_call_iv_dot_col {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaPtr : BitVec 64} {thetaWs : List (BitVec 64)}
    {colNormPtr : BitVec 64} {colNormWs : List (BitVec 64)}
    {screenPtr : BitVec 64} {scrBs : List (BitVec 8)}
    {outPtr : BitVec 64} {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    {j : BitVec 64} {args : Tup (Arg Val) [i64, i64, i64, i64, i64]}
    {K : Tup Val [.bool] → Expr Val Cont rs}
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hVal : ValidatedProb ps pb P) (hthetaL : thetaWs.length = P.n)
    (hj : j.toNat < P.p)
    (hm : ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs outPtr out R m)
    (hvs : vals args = (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
      outPtr + 32#64, outPtr + 40#64, ()))
    (hcont : ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
      ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs outPtr { out with tmp_lo := lo', tmp_hi := hi' } R m' →
      (ok = true →
        f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        f64ValRat lo' ≤ P.xtVec θ ⟨j.toNat, hj⟩ ∧ P.xtVec θ ⟨j.toNat, hj⟩ ≤ f64ValRat hi') →
      wp Γ Q X (K (ok, ())) m') :
    wp Γ Q X (Expr.call "iv_dot_f64" args K) m := by
  let colWs := (pb.xWs.drop (j.toNat * P.n)).take P.n
  let Rrest : Mem 64 → Prop :=
    ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
      array (t := i8) screenPtr scrBs ⋆
      (array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
       array64 (outPtr + 48#64) [out.certified, out.screenedCount, out.errCode]) ⋆ R
  have hmSplit : (cell64 (outPtr + 32#64) out.tmp_lo ⋆
      cell64 (outPtr + 40#64) out.tmp_hi ⋆ Rrest) m := by
    unfold ScreenMem at hm; rw [bwenCertOutMem_tmp_split] at hm
    exact sep_cast hm (by dsimp only [Rrest]; ac_rfl)
  have hPn := hVal.1; have hxL := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hnM := P.hn.2; unfold bwenMaxDim at hnM
  have hcolLen : colWs.length = ps.n.toNat := by
    dsimp only [colWs]; rw [List.length_take, List.length_drop, hxL, hPn]
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1; omega
  refine head_wp_call hvs
    (hDot _ m _ X ⟨colWs, thetaWs, out.tmp_lo, out.tmp_hi, Rrest, hmSplit, ?_,
      hcolLen, by omega, by omega, fun ok lo' hi' m' hm' hok => ?_⟩)
  · intro mR hmR
    exact ⟨probMem_has_col (R := array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
        array (t := i8) screenPtr scrBs ⋆
        (array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
         array64 (outPtr + 48#64) [out.certified, out.screenedCount, out.errCode]) ⋆ R)
        hVal j hj (sep_cast hmR (by dsimp only [Rrest]; ac_rfl)),
      ⟨ProbMem probPtr ps pb ⋆ array64 colNormPtr colNormWs ⋆
        array (t := i8) screenPtr scrBs ⋆
        (array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
         array64 (outPtr + 48#64) [out.certified, out.screenedCount, out.errCode]) ⋆ R,
       sep_cast hmR (by dsimp only [Rrest]; ac_rfl)⟩⟩
  · have hmBack : ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs outPtr { out with tmp_lo := lo', tmp_hi := hi' } R m' := by
      unfold ScreenMem; rw [bwenCertOutMem_tmp_split]
      exact sep_cast hm' (by dsimp only [Rrest]; ac_rfl)
    refine hcont ok lo' hi' m' hmBack fun hokT => ?_
    obtain ⟨hloF, hhiF, _, hloLe, hhiGe⟩ := hok hokT
    refine ⟨hloF, hhiF, ?_⟩
    have hdotEq : dot (fun i : Fin ps.n.toNat => f64ValRat (colWs.getD i.val 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
        P.xtVec (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hj⟩ := by
      have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold UnifiedProb.xtVec UnifiedProb.col dot
      have hfin : ∀ (m1 m2 : Nat) (heq : m1 = m2) (f1 : Fin m1 → Rat) (f2 : Fin m2 → Rat),
          (∀ (k : Nat) (hk1 : k < m1) (hk2 : k < m2), f1 ⟨k, hk1⟩ = f2 ⟨k, hk2⟩) →
          finSum f1 = finSum f2 := by
        intro m1 m2 heq; subst heq; intro f1 f2 hf
        exact finSum_congr fun k => hf k.val k.isLt k.isLt
      refine hfin ps.n.toNat P.n hPn _ _ fun k hk1 hk2 => ?_
      have hget : colWs.getD k 0#64 = pb.xWs.getD (j.toNat * P.n + k) 0#64 := by
        dsimp only [colWs]
        have hlt : j.toNat * P.n + k < pb.xWs.length := by
          rw [hxL]
          have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1; omega
        rw [getD_eq_getElem _ k 0#64 (by rw [hcolLen]; exact hk1),
          List.getElem_take, List.getElem_drop, getElem_eq_getD pb.xWs 0#64 hlt rfl]
      dsimp only
      rw [hget, (hX ⟨k, hk2⟩ ⟨j.toNat, hj⟩).2]
    rw [hdotEq] at hloLe hhiGe
    exact ⟨hloLe, hhiGe⟩

private theorem wp_call_group_is_pure {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaPtr : BitVec 64} {thetaWs : List (BitVec 64)}
    {colNormPtr : BitVec 64} {colNormWs : List (BitVec 64)}
    {screenPtr : BitVec 64} {scrBs : List (BitVec 8)}
    {outPtr : BitVec 64} {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    {g0 g1 : BitVec 64} {args : Tup (Arg Val) [i64, i64, i64]}
    {K : Tup Val [.bool] → Expr Val Cont rs}
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    (hVal : ValidatedProb ps pb P)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hm : ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs outPtr out R m)
    (hvs : vals args = (probPtr, g0, g1, ()))
    (hcont : ∀ ok : Bool, wp Γ Q X (K (ok, ())) m) :
    wp Γ Q X (Expr.call "bwen_group_is_pure" args K) m := by
  refine head_wp_call hvs
    (hPure _ m _ X ⟨ps, pb, P,
      array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
        array (t := i8) screenPtr scrBs ⋆ BwenCertOutMem outPtr out ⋆ R,
      sep_cast hm (by unfold ScreenMem; ac_rfl),
      hVal, hg01, hg1p, fun ok _ => hcont ok⟩)

/-! ## 3. Structural Sub-ASTs (`c0_subexpr!`) for the Three Block Branches -/

private c0_subexpr! dispatchSub from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry]

private c0_subexpr! bwenBranchSub from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, body 0]

private c0_subexpr! groupSglBranchSub from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! elitistBranchSub from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT]

/-! ## 4. Branch 3 (`ELITIST`): Memory-Safety & Termination (`elitist_branch_wp`) -/

private theorem elitist_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J : Cont []} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    (hVal : ValidatedProb ps pb P)
    (hthetaL : thetaWs.length = P.n) (hcnL : colNormWs.length = P.p)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hSt : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R ml)
    (hJ : ∀ m', MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R m' → J () m') :
    wp Γ Q X
      (elitistBranchSub probPtr thetaPtr colNormPtr screenPtr outPtr
        ps.n out0.rad_hi g0 g1 (J, ())) ml := by
  unfold elitistBranchSub
  have hpM := P.hp.2; unfold bwenMaxDim at hpM
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Outer join after `if (bwen_group_is_pure(...)) { Loop 3a }`
  fjoin (fun (_mg, _) m1 => MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
    screenPtr outPtr out0 R m1)
  · -- Loop 3b: `while (j < g1)`
    rename_i mg m1 hSt1
    floop_inv
      (inv := fun (j, _) m2 => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
        MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
          screenPtr outPtr out0 R m2)
      (μ := fun (j, _) => g1.toNat - j.toNat)
    · fjump
      exact ⟨Nat.le_refl _, hg01, hSt1⟩
    · rename_i Jb m2 ihb hj0 hj1 hSt2
      obtain ⟨scr2, out2, hscrL2, hOut2, hm2⟩ := hSt2
      dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
        BwenCertOutMem, BwenCertOutStruct.toWords] at hm2
      sym =>
        fsteps_nogrp
        · -- `j < g1`
          ftactic =>
            have hjLt : j.toNat < P.p := by omega
            have hjS : j.toNat < scr2.length := by omega
            have hjLo : j.toNat < pb.loWs.length := by omega
            have hjHi : j.toNat < pb.hiWs.length := by omega
            have hj1' := bv64_add1_toNat j (by omega)
            fjoin0 (MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
              screenPtr outPtr out0 R)
            · rename_i m3 hSt3
              sym =>
                fsteps_nogrp
                · ftactic => rw [hj1']; omega
                · ftactic => exact ⟨by rw [hj1']; omega, by rw [hj1']; omega, hSt3⟩
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    fjoin0 (MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                      screenPtr outPtr out0 R)
                    · rename_i m3 hSt3
                      fjump
                      exact hSt3
                    · sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_iv_dot_col hDot hVal hthetaL hjLt hm2 rfl
                            fun ok lo' hi' m3 hm3 _ => ?_
                          let out3 := { out2 with tmp_lo := lo', tmp_hi := hi' }
                          have hOut3 : OutPreserved out0 out3 := hOut2
                          have hSt3 : MemSafeState probPtr ps pb P thetaPtr thetaWs
                              colNormPtr colNormWs screenPtr outPtr out0 R m3 :=
                            ⟨scr2, out3, hscrL2, hOut3, hm3⟩
                          dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                            BwenCertOutMem, BwenCertOutStruct.toWords] at hm3
                          have hjCn : j.toNat < colNormWs.length := by omega
                          have hjLp : j.toNat < pb.lpWs.length := by omega
                          have hjLn : j.toNat < pb.lnWs.length := by omega
                          sym =>
                            fsteps_nogrp
                            · fcall hMulHi
                              fsteps_nogrp
                              fcall hSubLo
                              fsteps_nogrp
                              fcall hAddHi
                              fsteps_nogrp
                              ftactic =>
                                fjoin0 (MemSafeState probPtr ps pb P thetaPtr thetaWs
                                  colNormPtr colNormWs screenPtr outPtr out0 R)
                                · rename_i m4 hSt4
                                  fjump; exact hSt4
                                · sym =>
                                    fsteps_nogrp
                                    · fcall hSubHi
                                      fsteps_nogrp
                                      fcall hSubHi
                                      fsteps_nogrp
                                      ftactic =>
                                        fjoin0 (MemSafeState probPtr ps pb P thetaPtr thetaWs
                                          colNormPtr colNormWs screenPtr outPtr out0 R)
                                        · rename_i m4 hSt4
                                          fjump; exact hSt4
                                        · sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                refine ⟨scr2.set j.toNat 1#8, out3,
                                                  by rw [List.length_set]; exact hscrL2, hOut3, ?_⟩
                                                dsimp only [ScreenMem, ProbMem, BwenProbMem,
                                                  BwenProbStruct.toWords, BwenCertOutMem,
                                                  BwenCertOutStruct.toWords]
                                                framecalc
                                            · ftactic => exact hSt3
                                            · ftactic => exact hSt3
                                            · ftactic => exact hSt3
                                            · ftactic => exact hSt3
                                    · ftactic => exact hSt3
                                    · ftactic => exact hSt3
                            · ftactic => exact hSt3
                · ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
                · ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
                · ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
        · -- `j = g1`: jump to outer `J`
          ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
  · -- Entry: `if (bwen_group_is_pure(prob, g0, g1)) { Loop 3a }`
    obtain ⟨scr0, outS, hscrL0, hOutS, hm0⟩ := hSt
    refine wp_call_group_is_pure hPure hVal hg01 hg1p hm0 rfl fun okP => ?_
    sym =>
      fsteps_nogrp
      · -- Pure Elitist: Loop 3a (`while (k < g1)`)
        ftactic =>
          floop_inv
            (inv := fun (_mg, k, _) m2 => g0.toNat ≤ k.toNat ∧ k.toNat ≤ g1.toNat ∧
              MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                screenPtr outPtr out0 R m2)
            (μ := fun (_, k, _) => g1.toNat - k.toNat)
          · fjump
            exact ⟨Nat.le_refl _, hg01, scr0, outS, hscrL0, hOutS, hm0⟩
          · rename_i Ja m2 iha hk0 hk1 hSt2
            obtain ⟨scr2, out2, hscrL2, hOut2, hm2⟩ := hSt2
            dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
              BwenCertOutMem, BwenCertOutStruct.toWords] at hm2
            sym =>
              fsteps_nogrp
              · -- `k < g1`
                ftactic =>
                  have hkLt : k.toNat < P.p := by omega
                  have hk1' := bv64_add1_toNat k (by omega)
                  fjoin (fun (_mg', _) m3 =>
                    MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                      screenPtr outPtr out0 R m3)
                  · rename_i mg' m3 hSt3
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [hk1']; omega
                      · ftactic => exact ⟨by rw [hk1']; omega, by rw [hk1']; omega, hSt3⟩
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_iv_dot_col hDot hVal hthetaL hkLt hm2 rfl
                          fun ok lo' hi' m3 hm3 _ => ?_
                        let out3 := { out2 with tmp_lo := lo', tmp_hi := hi' }
                        have hOut3 : OutPreserved out0 out3 := hOut2
                        have hSt3 : MemSafeState probPtr ps pb P thetaPtr thetaWs
                            colNormPtr colNormWs screenPtr outPtr out0 R m3 :=
                          ⟨scr2, out3, hscrL2, hOut3, hm3⟩
                        dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                          BwenCertOutMem, BwenCertOutStruct.toWords] at hm3
                        have hkCn : k.toNat < colNormWs.length := by omega
                        have hkLp : k.toNat < pb.lpWs.length := by omega
                        have hkLn : k.toNat < pb.lnWs.length := by omega
                        sym =>
                          fsteps_nogrp
                          · fcall hMulHi
                            fsteps_nogrp
                            fcall hSubLo
                            fsteps_nogrp
                            fcall hAddHi
                            fsteps_nogrp
                            ftactic =>
                              fjoin (fun (_mg', _) m4 =>
                                MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                                  screenPtr outPtr out0 R m4)
                              · rename_i mg' m4 hSt4
                                fjump; exact hSt4
                              · sym =>
                                  fsteps_nogrp
                                  · fcall hSubLo
                                    fsteps_nogrp
                                    fcall hSubLo
                                    fsteps_nogrp
                                    ftactic =>
                                      -- `iv_max(lb_p, lb_n)`
                                      fjoin_same
                                      · -- `iv_max(0.0, ...)`
                                        fjoin_same
                                        · -- `if (iv_is_finite(lb_k) && lb_k > mg_lo)`
                                          fjoin_same
                                          · sym => fsteps_nogrp; ftactic => exact hSt3
                                          · sym => fsteps
                                        · sym => fsteps
                                      · sym => fsteps
                                  · ftactic => exact hSt3
                                  · ftactic => exact hSt3
                          · ftactic => exact hSt3
              · -- `k = g1`: jump to outer join
                ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
      · -- Not pure Elitist: jump to outer join with `mg_lo = 0`
        ftactic => exact ⟨scr0, outS, hscrL0, hOutS, hm0⟩

/-! ## 5. Branch 2 (`GROUP_SGL`): Memory-Safety & Termination (`group_sgl_branch_wp`) -/

private theorem group_sgl_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr g0 g1 gw : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J : Cont []} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hVal : ValidatedProb ps pb P)
    (hthetaL : thetaWs.length = P.n) (hcnL : colNormWs.length = P.p)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hSt : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R ml)
    (hJ : ∀ m', MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R m' → J () m') :
    wp Γ Q X
      (groupSglBranchSub probPtr thetaPtr colNormPtr screenPtr outPtr
        ps.n out0.rad_hi g0 g1 gw (J, ())) ml := by
  unfold groupSglBranchSub
  have hpM := P.hp.2; unfold bwenMaxDim at hpM
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Loop 2a: `while (j < g1)`
  floop_inv
    (inv := fun (_az, _gsq, j, _) m2 => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr outPtr out0 R m2)
    (μ := fun (_, _, j, _) => g1.toNat - j.toNat)
  · fjump
    exact ⟨Nat.le_refl _, hg01, hSt⟩
  · rename_i J2a m2 ih2a hj0 hj1 hSt2
    obtain ⟨scr2, out2, hscrL2, hOut2, hm2⟩ := hSt2
    dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
      BwenCertOutMem, BwenCertOutStruct.toWords] at hm2
    sym =>
      fsteps_nogrp
      · -- `j < g1`
        ftactic =>
          have hjLt : j.toNat < P.p := by omega
          have hjS : j.toNat < scr2.length := by omega
          have hjRho : j.toNat < pb.rhoWs.length := by omega
          have hjLo : j.toNat < pb.loWs.length := by omega
          have hjHi : j.toNat < pb.hiWs.length := by omega
          have hj1' := bv64_add1_toNat j (by omega)
          -- Join A: `if (rho[j] != 0 || lo[j] > 0 || hi[j] < 0) { all_zero_ok = false; }`
          fjoin_same
          · -- Join B: merge `if (screen_out[j] == ACTIVE)` before `j = j + 1; jump J2a`
            fjoin (fun (_az', _gsq', _) m3 =>
              MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                screenPtr outPtr out0 R m3)
            · rename_i az' gsq' m3 hSt3
              sym =>
                fsteps_nogrp
                · ftactic => rw [hj1']; omega
                · ftactic => exact ⟨by rw [hj1']; omega, by rw [hj1']; omega, hSt3⟩
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    -- Pass-through join for `if (!iv_dot_f64(...)) ... else ...`
                    fjoin (fun (_az', _gsq', _) m3 =>
                      MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                        screenPtr outPtr out0 R m3)
                    · rename_i az' gsq' m3 hSt3
                      sym => fsteps_nogrp; ftactic => exact hSt3
                    · sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_iv_dot_col hDot hVal hthetaL hjLt hm2 rfl
                            fun ok lo' hi' m3 hm3 _ => ?_
                          let out3 := { out2 with tmp_lo := lo', tmp_hi := hi' }
                          have hOut3 : OutPreserved out0 out3 := hOut2
                          have hSt3 : MemSafeState probPtr ps pb P thetaPtr thetaWs
                              colNormPtr colNormWs screenPtr outPtr out0 R m3 :=
                            ⟨scr2, out3, hscrL2, hOut3, hm3⟩
                          dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                            BwenCertOutMem, BwenCertOutStruct.toWords] at hm3
                          have hjCn : j.toNat < colNormWs.length := by omega
                          have hjLp : j.toNat < pb.lpWs.length := by omega
                          have hjLn : j.toNat < pb.lnWs.length := by omega
                          sym =>
                            fsteps_nogrp
                            · fcall hMulHi
                              fsteps_nogrp
                              fcall hSubLo
                              fsteps_nogrp
                              fcall hAddHi
                              fsteps_nogrp
                              ftactic =>
                                -- Join for `if (iv_is_finite(vlo_s) && iv_is_finite(vhi_s))`
                                fjoin (fun (_az', _gsq', _) m4 =>
                                  MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                                    screenPtr outPtr out0 R m4)
                                · rename_i az' gsq' m4 hSt4
                                  sym => fsteps_nogrp; ftactic => exact hSt4
                                · sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        -- Join for optional `screen_out[j] = BWEN_SCREEN_ZERO`
                                        fjoin0 (MemSafeState probPtr ps pb P thetaPtr thetaWs
                                          colNormPtr colNormWs screenPtr outPtr out0 R)
                                        · rename_i m4 hSt4
                                          sym =>
                                            fsteps_nogrp
                                            fcall hSubHi
                                            fsteps_nogrp
                                            fcall hSubHi
                                            fsteps_nogrp
                                            ftactic =>
                                              -- `iv_max(sp, sn)`
                                              fjoin_same
                                              · -- `iv_max(0.0, ...)`
                                                fjoin_same
                                                · sym =>
                                                    fsteps_nogrp
                                                    fcall hMulHi
                                                    fsteps_nogrp
                                                    fcall hAddHi
                                                    fsteps_nogrp
                                                    ftactic => exact hSt4
                                                · sym => fsteps
                                              · sym => fsteps
                                        · sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                refine ⟨scr2.set j.toNat 1#8, out3,
                                                  by rw [List.length_set]; exact hscrL2, hOut3, ?_⟩
                                                dsimp only [ScreenMem, ProbMem, BwenProbMem,
                                                  BwenProbStruct.toWords, BwenCertOutMem,
                                                  BwenCertOutStruct.toWords]
                                                framecalc
                                            · ftactic => exact hSt3
                                            · ftactic => exact hSt3
                                            · ftactic => exact hSt3
                                            · ftactic => exact hSt3
                                    · ftactic => exact hSt3
                                    · ftactic => exact hSt3
                            · ftactic => exact hSt3
                · ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
          · sym => fsteps_nogrp
      · -- Exit Loop 2a (`j = g1`): optional group-zero Loop 2b
        ftactic =>
          fjoin (fun (_j', _) m3 =>
            MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
              screenPtr outPtr out0 R m3)
          · rename_i j' m3 hSt3
            fjump; exact hSt3
          · sym =>
              fsteps_nogrp
              · fcall hSqrtHi
                fsteps_nogrp
                · ftactic =>
                    -- Loop 2b: `while (j < g1) { screen_out[j] = BWEN_SCREEN_ZERO; j++; }`
                    floop_inv
                      (inv := fun (j2, _) m3 => g0.toNat ≤ j2.toNat ∧ j2.toNat ≤ g1.toNat ∧
                        MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                          screenPtr outPtr out0 R m3)
                      (μ := fun (j2, _) => g1.toNat - j2.toNat)
                    · fjump
                      exact ⟨Nat.le_refl _, hg01, scr2, out2, hscrL2, hOut2, hm2⟩
                    · rename_i J2b m3 ih2b hj20 hj21 hSt3
                      obtain ⟨scr3, out3, hscrL3, hOut3, hm3⟩ := hSt3
                      dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                        BwenCertOutMem, BwenCertOutStruct.toWords] at hm3
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hj21' := bv64_add1_toNat j2 (by omega)
                            rw [hj21']; omega
                        · ftactic =>
                            have hj21' := bv64_add1_toNat j2 (by omega)
                            refine ⟨by rw [hj21']; omega, by rw [hj21']; omega,
                              scr3.set j2.toNat 1#8, out3,
                              by rw [List.length_set]; exact hscrL3, hOut3, ?_⟩
                            dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                              BwenCertOutMem, BwenCertOutStruct.toWords]
                            framecalc
                        · ftactic => exact ⟨scr3, out3, hscrL3, hOut3, hm3⟩
                · ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
              · ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
              · ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩

/-! ## 6. Branch 1 (`BWEN` / `gw = 0`): Tier-1 Gap-Safe Soundness (`bwen_branch_wp`) -/

private theorem bwen_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {scrBs0 : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {J : Cont []} {ml : Mem 64}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hVal : ValidatedProb ps pb P)
    (hthetaL : thetaWs.length = P.n) (hcnL : colNormWs.length = P.p)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hSt : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R ml)
    (hJ : ∀ m', ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m' → J () m') :
    wp Γ Q X
      (bwenBranchSub probPtr thetaPtr colNormPtr screenPtr outPtr
        ps.n out0.rad_hi g0 g1 (J, ())) ml := by
  unfold bwenBranchSub
  have hpM := P.hp.2; unfold bwenMaxDim at hpM
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  floop_inv
    (inv := fun (j, _) m2 => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R m2)
    (μ := fun (j, _) => g1.toNat - j.toNat)
  · fjump
    exact ⟨Nat.le_refl _, hg01, hSt⟩
  · rename_i J1 m2 ih1 hj0 hj1 hSt2
    obtain ⟨scr2, out2, hInv2, hOut2, hm2⟩ := hSt2
    have hscrL2 : scr2.length = P.p := hInv2.1
    dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
      BwenCertOutMem, BwenCertOutStruct.toWords] at hm2
    sym =>
      fsteps_nogrp
      · -- `j < g1`
        ftactic =>
          have hjLt : j.toNat < P.p := by omega
          let jF : Fin P.p := ⟨j.toNat, hjLt⟩
          have hjS : j.toNat < scr2.length := by omega
          have hjLo : j.toNat < pb.loWs.length := by omega
          have hjHi : j.toNat < pb.hiWs.length := by omega
          have hj1' := bv64_add1_toNat j (by omega)
          have hCj := hCoord jF
          let lj := pb.loWs.getD j.toNat 0#64
          let hj := pb.hiWs.getD j.toNat 0#64
          have hloElem : pb.loWs[j.toNat]'hjLo = lj := getElem_eq_getD pb.loWs 0#64 hjLo rfl
          have hhiElem : pb.hiWs[j.toNat]'hjHi = hj := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
          -- Join 1: merge `if (screen_out[j] == ACTIVE)` before `j = j + 1; jump J1`
          fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
            screenPtr scrBs0 outPtr out0 R)
          · rename_i m3 hSt3
            sym =>
              fsteps_nogrp
              · ftactic => rw [hj1']; omega
              · ftactic => exact ⟨by rw [hj1']; omega, by rw [hj1']; omega, hSt3⟩
          · sym =>
              fsteps_nogrp
              · -- `screen_out[j] == ACTIVE`
                ftactic =>
                  -- Join 2: merge `if (lj == hj)` and `else if (iv_dot_f64(...))`
                  fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                    screenPtr scrBs0 outPtr out0 R)
                  · rename_i m3 hSt3
                    fjump; exact hSt3
                  · sym =>
                      fsteps_nogrp
                      · -- Case `lj == hj`
                        ftactic =>
                          have hEqLH : fcmpLeaf .eq .d lj hj = true := by
                            rw [← hloElem, ← hhiElem]; assumption
                          fjoin_same (fun (code, _) =>
                            (code = 1#32 ∧ fcmpLeaf .eq .d lj 0#64 = true) ∨
                            (code = 2#32 ∧ fcmpLeaf .eq .d lj 0#64 = false))
                          · rename_i code hcode
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine ⟨scr2.set j.toNat (BitVec.truncate 8 code), out2, ?_,
                                  hOut2, ?_⟩
                                · refine screenInv_set hInv2 jF _
                                    fun loVal hiVal hlo hhi hcurv βstar hctx => ?_
                                  have hloD : decodeLoBound lj = some (some (loVal jF)) := by
                                    rw [← hlo jF]; exact hCj.2.2.2.2.2.2.1
                                  have hhiD : decodeHiBound hj = some (some (hiVal jF)) := by
                                    rw [← hhi jF]; exact hCj.2.2.2.2.2.2.2
                                  obtain ⟨hljF, hljV⟩ := decodeLoBound_some_some hloD
                                  obtain ⟨hhjF, hhjV⟩ := decodeHiBound_some_some hhiD
                                  have hlvEq : loVal jF = hiVal jF := by
                                    rw [← hljV, ← hhjV]
                                    exact (fcmpLeaf_eq_rat_eq hljF hhjF).mp hEqLH
                                  have hboxJ := hctx.2.1 jF
                                  have hβEq : βstar jF = loVal jF := by
                                    change loVal jF ≤ βstar jF ∧ βstar jF ≤ hiVal jF at hboxJ
                                    grind
                                  rcases hcode with ⟨rfl, hlj0⟩ | ⟨rfl, _⟩
                                  · have h0 : loVal jF = 0 := by
                                      rw [← hljV]; exact (fcmpLeaf_eq_zero_iff hljF).mp hlj0
                                    refine ⟨fun _ => hβEq.trans h0,
                                      fun h => absurd h (by decide),
                                      fun h => absurd h (by decide)⟩
                                  · refine ⟨fun h => absurd h (by decide),
                                      fun _ => hβEq, fun h => absurd h (by decide)⟩
                                · dsimp only [ScreenMem, ProbMem, BwenProbMem,
                                    BwenProbStruct.toWords, BwenCertOutMem,
                                    BwenCertOutStruct.toWords]
                                  framecalc
                          · sym =>
                              fsteps_nogrp
                              · ftactic => left; exact ⟨rfl, by rw [← hloElem]; assumption⟩
                              · ftactic => right; exact ⟨rfl, by rw [← hloElem]; assumption⟩
                      · -- Case `lj != hj`: call `iv_dot_f64`
                        ftactic =>
                          fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                            screenPtr scrBs0 outPtr out0 R)
                          · rename_i m3 hSt3
                            fjump; exact hSt3
                          · sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_call_iv_dot_col hDot hVal hthetaL hjLt hm2 rfl
                                  fun ok lo' hi' m3 hm3 hdotOk => ?_
                                let out3 := { out2 with tmp_lo := lo', tmp_hi := hi' }
                                have hOut3 : OutPreserved out0 out3 := hOut2
                                have hSt3 : ScreenState probPtr ps pb P thetaPtr thetaWs
                                    colNormPtr colNormWs screenPtr scrBs0 outPtr out0 R m3 :=
                                  ⟨scr2, out3, hInv2, hOut3, hm3⟩
                                dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                                  BwenCertOutMem, BwenCertOutStruct.toWords] at hm3
                                have hjCn : j.toNat < colNormWs.length := by omega
                                have hjLp : j.toNat < pb.lpWs.length := by omega
                                have hjLn : j.toNat < pb.lnWs.length := by omega
                                have hjRh : j.toNat < pb.rhoWs.length := by omega
                                have hcnElem : colNormWs[j.toNat]'hjCn =
                                    colNormWs.getD j.toNat 0#64 :=
                                  getElem_eq_getD colNormWs 0#64 hjCn rfl
                                have hlpElem : pb.lpWs[j.toNat]'hjLp = pb.lpWs.getD j.toNat 0#64 :=
                                  getElem_eq_getD pb.lpWs 0#64 hjLp rfl
                                have hlnElem : pb.lnWs[j.toNat]'hjLn = pb.lnWs.getD j.toNat 0#64 :=
                                  getElem_eq_getD pb.lnWs 0#64 hjLn rfl
                                have hrhElem : pb.rhoWs[j.toNat]'hjRh =
                                    pb.rhoWs.getD j.toNat 0#64 :=
                                  getElem_eq_getD pb.rhoWs 0#64 hjRh rfl
                                sym =>
                                  fsteps_nogrp
                                  · -- `iv_dot_f64` returned `true`
                                    fcall hMulHi; rename_i delta hdel
                                    fsteps_nogrp
                                    fcall hSubLo; rename_i vlo hvlo
                                    fsteps_nogrp
                                    fcall hAddHi; rename_i vhi hvhi
                                    fsteps_nogrp
                                    ftactic =>
                                      obtain ⟨hlo'F, hhi'F, hdotLo, hdotHi⟩ :=
                                        hdotOk (by assumption)
                                      -- Join for `if (iv_is_finite(vlo) && iv_is_finite(vhi))`
                                      fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs
                                        colNormPtr colNormWs screenPtr scrBs0 outPtr out0 R)
                                      · rename_i m4 hSt4
                                        fjump; exact hSt4
                                      · sym =>
                                          fsteps_nogrp
                                          · -- Both `vlo` and `vhi` finite!
                                            ftactic =>
                                              have hvloF : f64IsFinite vlo = true :=
                                                (f64IsFinite_iff_expMask vlo).mpr (by assumption)
                                              have hvhiF : f64IsFinite vhi = true :=
                                                (f64IsFinite_iff_expMask vhi).mpr (by assumption)
                                              obtain ⟨_, hdelF, hvloLe⟩ := hvlo hvloF
                                              obtain ⟨_, _, hvhiGe⟩ := hvhi hvhiF
                                              obtain ⟨_, _, hdelGe⟩ := hdel hdelF
                                              rw [hcnElem] at hdelGe
                                              -- Shared dual-sphere correlation bracket for `jF`:
                                              have hCorr : ∀ loVal hiVal hlo hhi hcurv βstar,
                                                  Tier1Ctx P thetaWs colNormWs out0.rad_hi scrBs0
                                                    loVal hiVal hlo hhi hcurv βstar →
                                                  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
                                                  f64ValRat vlo ≤ B.corr βstar jF ∧
                                                  B.corr βstar jF ≤ f64ValRat vhi :=
                                                fun loVal hiVal hlo hhi hcurv βstar hctx => by
                                                  have hCNj := hctx.2.2.2.2.2.2.2.1 jF
                                                  exact corr_bracket_of_sphere
                                                    (P.toBwenProblem loVal hiVal hlo hhi hcurv) jF
                                                    hCNj.2.1 hCNj.2.2
                                                    hctx.2.2.2.2.2.1 hctx.2.2.2.2.2.2.1
                                                    hdotLo hdotHi hdelGe hvloLe hvhiGe
                                              -- Join R12_after: merges Rules 1 & 2 before Rule 3
                                              fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs
                                                colNormPtr colNormWs screenPtr scrBs0 outPtr out0 R)
                                              · -- Rule 3 (`if (screen_out[j] == 0 && fin(hj))`)
                                                rename_i m4 hSt4
                                                obtain ⟨scr4, out4, hInv4, hOut4, hm4⟩ := hSt4
                                                have hscrL4 : scr4.length = P.p := hInv4.1
                                                have hjS4 : j.toNat < scr4.length := by omega
                                                have hSt4' : ScreenState probPtr ps pb P thetaPtr
                                                    thetaWs colNormPtr colNormWs screenPtr scrBs0
                                                    outPtr out0 R m4 :=
                                                  ⟨scr4, out4, hInv4, hOut4, hm4⟩
                                                dsimp only [ScreenMem, ProbMem, BwenProbMem,
                                                  BwenProbStruct.toWords, BwenCertOutMem,
                                                  BwenCertOutStruct.toWords] at hm4
                                                fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs
                                                  colNormPtr colNormWs screenPtr scrBs0
                                                  outPtr out0 R)
                                                · rename_i m5 hSt5
                                                  fjump; exact hSt5
                                                · sym =>
                                                    fsteps_nogrp
                                                    · -- `screen_out[j] == 0 && fin(hj)`
                                                      ftactic =>
                                                        have hhjF : f64IsFinite hj = true :=
                                                          (f64IsFinite_iff_expMask hj).mpr (by
                                                            rw [← hhiElem]; assumption)
                                                        -- `base_h = (hj <= 0.0) ? -ln : lp`
                                                        fjoin_same (fun (bh, _) =>
                                                          f64IsFinite bh = true ∧
                                                          f64ValRat bh =
                                                            if f64ValRat hj ≤ 0 then -P.lamNeg jF
                                                            else P.lamPos jF)
                                                        · rename_i bh hbh
                                                          sym =>
                                                            fsteps_nogrp
                                                            fcall hMulHi; rename_i rhHi hrhHi
                                                            fsteps_nogrp
                                                            fcall hAddHi; rename_i thrHi hthrHi
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              fjoin0 (ScreenState probPtr ps pb P
                                                                thetaPtr thetaWs colNormPtr
                                                                colNormWs screenPtr scrBs0
                                                                outPtr out0 R)
                                                              · rename_i m5 hSt5
                                                                fjump; exact hSt5
                                                              · sym =>
                                                                  fsteps_nogrp
                                                                  · -- Rule 3 fires: store HI (3)
                                                                    ftactic =>
                                                                      have hthrF :
                                                                          f64IsFinite thrHi = true
                                                                        :=
                                                                        (f64IsFinite_iff_expMask
                                                                          thrHi).mpr (by assumption)
                                                                      obtain ⟨_, hrhF, haddGe⟩ :=
                                                                        hthrHi hthrF
                                                                      obtain ⟨_, _, hmulGe⟩ :=
                                                                        hrhHi hrhF
                                                                      rw [hrhElem, hhiElem]
                                                                        at hmulGe
                                                                      have hgtV : f64ValRat thrHi <
                                                                          f64ValRat vlo :=
                                                                        (fcmpLeaf_eq_rat_gt hvloF
                                                                          hthrF).mp (by assumption)
                                                                      refine ⟨scr4.set j.toNat 3#8,
                                                                        out4, ?_, hOut4, ?_⟩
                                                                      · refine screenInv_set hInv4
                                                                          jF 3#8 fun loVal hiVal
                                                                          hlo hhi hcurv βstar
                                                                          hctx => ?_
                                                                        have hhiD : decodeHiBound hj
                                                                            = some (some (hiVal jF))
                                                                          := by
                                                                            rw [← hhi jF]
                                                                            exact hCj.2.2.2.2.2.2.2
                                                                        obtain ⟨_, hhjV⟩ :=
                                                                          decodeHiBound_some_some
                                                                            hhiD
                                                                        have hcb := hCorr loVal
                                                                          hiVal hlo hhi hcurv βstar
                                                                          hctx
                                                                        have hsat : βstar jF =
                                                                            (P.toBwenProblem loVal
                                                                              hiVal hlo hhi
                                                                              hcurv).hi jF := by
                                                                          refine tier1_screen_hi _
                                                                            hctx.2.1 hctx.2.2.1 jF
                                                                            ?_
                                                                          change (if hiVal jF ≤ 0
                                                                            then -P.lamNeg jF
                                                                            else P.lamPos jF) +
                                                                            P.rho jF * hiVal jF < _
                                                                          rw [← hhjV, ← hbh,
                                                                            ← hCj.2.2.2.2.2.1]
                                                                          grind
                                                                        exact ⟨fun h => absurd h
                                                                          (by decide),
                                                                          fun h => absurd h
                                                                          (by decide),
                                                                          fun _ => hsat⟩
                                                                      · dsimp only [ScreenMem,
                                                                          ProbMem, BwenProbMem,
                                                                          BwenProbStruct.toWords,
                                                                          BwenCertOutMem,
                                                                          BwenCertOutStruct.toWords]
                                                                        framecalc
                                                                  · ftactic => exact hSt4'
                                                                  · ftactic => exact hSt4'
                                                        · -- Entry of `base_h`
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic =>
                                                                have hle : f64ValRat hj ≤ 0 :=
                                                                  (fcmpLeaf_le_zero_iff hhjF).mp
                                                                    (by rw [← hhiElem]; assumption)
                                                                rw [hlnElem, f64IsFinite_fneg,
                                                                  f64ValRat_neg, hCj.2.2.2.1]
                                                                exact ⟨hCj.2.2.1, by simp [hle]⟩
                                                            · ftactic =>
                                                                have hnot : ¬(f64ValRat hj ≤ 0) :=
                                                                  fun h => by
                                                                    have ht :=
                                                                      (fcmpLeaf_le_zero_iff
                                                                        hhjF).mpr h
                                                                    rw [← hhiElem] at ht
                                                                    have hf : fcmpLeaf .le .d
                                                                        (pb.hiWs[j.toNat]'hjHi)
                                                                        0#64 = false :=
                                                                      by assumption
                                                                    rw [ht] at hf; cases hf
                                                                rw [hlpElem, hCj.2.1]
                                                                exact ⟨hCj.1, by simp [hnot]⟩
                                                    · ftactic => exact hSt4'
                                                    · ftactic => exact hSt4'
                                              · -- Entry of R12_after: Rule 1 + Rule 2
                                                -- Join R2_else: `else if (iv_is_finite(lj))`
                                                fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs
                                                  colNormPtr colNormWs screenPtr scrBs0
                                                  outPtr out0 R)
                                                · -- Body of R2_else: Rule 2
                                                  rename_i m4 hSt4
                                                  obtain ⟨scr4, out4, hInv4, hOut4, hm4⟩ := hSt4
                                                  have hscrL4 : scr4.length = P.p := hInv4.1
                                                  have hjS4 : j.toNat < scr4.length := by omega
                                                  have hSt4' : ScreenState probPtr ps pb P thetaPtr
                                                      thetaWs colNormPtr colNormWs screenPtr scrBs0
                                                      outPtr out0 R m4 :=
                                                    ⟨scr4, out4, hInv4, hOut4, hm4⟩
                                                  dsimp only [ScreenMem, ProbMem, BwenProbMem,
                                                    BwenProbStruct.toWords, BwenCertOutMem,
                                                    BwenCertOutStruct.toWords] at hm4
                                                  fjoin0 (ScreenState probPtr ps pb P thetaPtr
                                                    thetaWs colNormPtr colNormWs screenPtr scrBs0
                                                    outPtr out0 R)
                                                  · rename_i m5 hSt5
                                                    fjump; exact hSt5
                                                  · sym =>
                                                      fsteps_nogrp
                                                      · -- `iv_is_finite(lj)`
                                                        ftactic =>
                                                          have hljF : f64IsFinite lj = true :=
                                                            (f64IsFinite_iff_expMask lj).mpr (by
                                                              rw [← hloElem]; assumption)
                                                          -- `base_l = (lj >= 0.0) ? lp : -ln`
                                                          fjoin_same (fun (bl, _) =>
                                                            f64IsFinite bl = true ∧
                                                            f64ValRat bl =
                                                              if 0 ≤ f64ValRat lj then P.lamPos jF
                                                              else -P.lamNeg jF)
                                                          · rename_i bl hbl
                                                            sym =>
                                                              fsteps_nogrp
                                                              fcall hMulLo; rename_i rlLo hrlLo
                                                              fsteps_nogrp
                                                              fcall hAddLo; rename_i thrLo hthrLo
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                fjoin0 (ScreenState probPtr ps pb P
                                                                  thetaPtr thetaWs colNormPtr
                                                                  colNormWs screenPtr scrBs0
                                                                  outPtr out0 R)
                                                                · rename_i m5 hSt5
                                                                  fjump; exact hSt5
                                                                · sym =>
                                                                    fsteps_nogrp
                                                                    · -- Rule 2 fires: store LO (2)
                                                                      ftactic =>
                                                                        have hthrF :
                                                                            f64IsFinite thrLo = true
                                                                          :=
                                                                          (f64IsFinite_iff_expMask
                                                                            thrLo).mpr
                                                                            (by assumption)
                                                                        obtain ⟨_, hrlF, haddLe⟩ :=
                                                                          hthrLo hthrF
                                                                        obtain ⟨_, _, hmulLe⟩ :=
                                                                          hrlLo hrlF
                                                                        rw [hrhElem, hloElem]
                                                                          at hmulLe
                                                                        have hltV : f64ValRat vhi <
                                                                            f64ValRat thrLo :=
                                                                          (fcmpLeaf_eq_rat_lt hvhiF
                                                                            hthrF).mp
                                                                            (by assumption)
                                                                        refine ⟨scr4.set j.toNat
                                                                          2#8, out4, ?_, hOut4, ?_⟩
                                                                        · refine screenInv_set hInv4
                                                                            jF 2#8 fun loVal hiVal
                                                                            hlo hhi hcurv βstar
                                                                            hctx => ?_
                                                                          have hloD : decodeLoBound
                                                                              lj =
                                                                              some (some (loVal jF))
                                                                            := by
                                                                              rw [← hlo jF]
                                                                              exact
                                                                                hCj.2.2.2.2.2.2.1
                                                                          obtain ⟨_, hljV⟩ :=
                                                                            decodeLoBound_some_some
                                                                              hloD
                                                                          have hcb := hCorr loVal
                                                                            hiVal hlo hhi hcurv
                                                                            βstar hctx
                                                                          have hsat : βstar jF =
                                                                              (P.toBwenProblem loVal
                                                                                hiVal hlo hhi
                                                                                hcurv).lo jF := by
                                                                            refine tier1_screen_lo _
                                                                              hctx.2.1 hctx.2.2.1 jF
                                                                              ?_
                                                                            change _ <
                                                                              (if 0 ≤ loVal jF
                                                                               then P.lamPos jF
                                                                               else -P.lamNeg jF) +
                                                                              P.rho jF * loVal jF
                                                                            rw [← hljV, ← hbl,
                                                                              ← hCj.2.2.2.2.2.1]
                                                                            grind
                                                                          exact ⟨fun h => absurd h
                                                                            (by decide),
                                                                            fun _ => hsat,
                                                                            fun h => absurd h
                                                                            (by decide)⟩
                                                                        · dsimp only [ScreenMem,
                                                                           ProbMem, BwenProbMem,
                                                                           BwenProbStruct.toWords,
                                                                           BwenCertOutMem,
                                                                           BwenCertOutStruct.toWords
                                                                           ]
                                                                          framecalc
                                                                    · ftactic => exact hSt4'
                                                                    · ftactic => exact hSt4'
                                                          · -- Entry of `base_l`
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  have hge : 0 ≤ f64ValRat lj :=
                                                                    (fcmpLeaf_ge_zero_iff hljF).mp
                                                                      (by
                                                                        rw [← hloElem]; assumption)
                                                                  rw [hlpElem, hCj.2.1]
                                                                  exact ⟨hCj.1, by simp [hge]⟩
                                                              · ftactic =>
                                                                  have hnot : ¬(0 ≤ f64ValRat lj) :=
                                                                    fun h => by
                                                                      have ht :=
                                                                        (fcmpLeaf_ge_zero_iff
                                                                          hljF).mpr h
                                                                      rw [← hloElem] at ht
                                                                      have hf : fcmpLeaf .ge .d
                                                                          (pb.loWs[j.toNat]'hjLo)
                                                                          0#64 = false :=
                                                                        by assumption
                                                                      rw [ht] at hf; cases hf
                                                                  rw [hlnElem, f64IsFinite_fneg,
                                                                    f64ValRat_neg, hCj.2.2.2.1]
                                                                  exact ⟨hCj.2.2.1, by simp [hnot]⟩
                                                      · ftactic => exact hSt4'
                                                · -- Entry of R2_else: Rule 1
                                                  sym =>
                                                    fsteps_nogrp
                                                    · -- `lj <= 0 && 0 <= hj`
                                                      ftactic =>
                                                        have hljLe0 : fcmpLeaf .le .d lj 0#64 = true
                                                          := by rw [← hloElem]; assumption
                                                        have hhjGe0 : fcmpLeaf .le .d 0#64 hj = true
                                                          := by rw [← hhiElem]; assumption
                                                        -- Join R1_cond1: `vhi < lp || hj <= 0`
                                                        fjoin0_same (f64IsFinite hj = true →
                                                          f64ValRat vhi < P.lamPos jF ∨
                                                          f64ValRat hj ≤ 0)
                                                        · rename_i hCond1
                                                          -- Join R1_cond2: `vlo > -ln || lj >= 0`
                                                          fjoin0_same (f64IsFinite lj = true →
                                                            -P.lamNeg jF < f64ValRat vlo ∨
                                                            0 ≤ f64ValRat lj)
                                                          · rename_i hCond2
                                                            -- Rule 1 fires: store ZERO (1)
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                refine ⟨scr2.set j.toNat 1#8, out3,
                                                                  ?_, hOut3, ?_⟩
                                                                · refine screenInv_set hInv2 jF 1#8
                                                                    fun loVal hiVal hlo hhi hcurv
                                                                    βstar hctx => ?_
                                                                  have hloD : decodeLoBound lj =
                                                                      some (some (loVal jF)) := by
                                                                    rw [← hlo jF]
                                                                    exact hCj.2.2.2.2.2.2.1
                                                                  have hhiD : decodeHiBound hj =
                                                                      some (some (hiVal jF)) := by
                                                                    rw [← hhi jF]
                                                                    exact hCj.2.2.2.2.2.2.2
                                                                  obtain ⟨hljF, hljV⟩ :=
                                                                    decodeLoBound_some_some hloD
                                                                  obtain ⟨hhjF, hhjV⟩ :=
                                                                    decodeHiBound_some_some hhiD
                                                                  have hcb := hCorr loVal hiVal hlo
                                                                    hhi hcurv βstar hctx
                                                                  have hlo0 : loVal jF ≤ 0 := by
                                                                    rw [← hljV]
                                                                    exact (fcmpLeaf_le_zero_iff
                                                                      hljF).mp hljLe0
                                                                  have hhi0 : 0 ≤ hiVal jF := by
                                                                    rw [← hhjV]
                                                                    simpa [f64ValRat_zero] using
                                                                      (fcmpLeaf_eq_rat_le
                                                                        f64IsFinite_zero hhjF).mp
                                                                        hhjGe0
                                                                  have hpos : (P.toBwenProblem loVal
                                                                      hiVal hlo hhi hcurv).corr
                                                                      βstar jF < P.lamPos jF ∨
                                                                      hiVal jF ≤ 0 := by
                                                                    rcases hCond1 hhjF with h | h
                                                                    · left; grind
                                                                    · right; rw [← hhjV]; exact h
                                                                  have hneg : -P.lamNeg jF <
                                                                      (P.toBwenProblem loVal hiVal
                                                                        hlo hhi hcurv).corr βstar jF
                                                                      ∨ 0 ≤ loVal jF := by
                                                                    rcases hCond2 hljF with h | h
                                                                    · left; grind
                                                                    · right; rw [← hljV]; exact h
                                                                  have hzero : βstar jF = 0 :=
                                                                    tier1_screen_zero _ hctx.2.1
                                                                      hctx.2.2.1 jF hlo0 hhi0
                                                                      hpos hneg
                                                                  exact ⟨fun _ => hzero,
                                                                    fun h => absurd h (by decide),
                                                                    fun h => absurd h (by decide)⟩
                                                                · dsimp only [ScreenMem, ProbMem,
                                                                    BwenProbMem,
                                                                    BwenProbStruct.toWords,
                                                                    BwenCertOutMem,
                                                                    BwenCertOutStruct.toWords]
                                                                  framecalc
                                                          · -- Entry of R1_cond2
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  intro _
                                                                  left
                                                                  have hnf : f64IsFinite
                                                                      (pb.lnWs[j.toNat]'hjLn ^^^
                                                                        0x8000000000000000#64) =
                                                                      true := by
                                                                    rw [f64IsFinite_fneg, hlnElem]
                                                                    exact hCj.2.2.1
                                                                  have hgt :=
                                                                    (fcmpLeaf_eq_rat_gt hvloF
                                                                      hnf).mp (by assumption)
                                                                  rw [f64ValRat_neg, hlnElem,
                                                                    hCj.2.2.2.1] at hgt
                                                                  exact hgt
                                                              · ftactic =>
                                                                  intro hljF
                                                                  right
                                                                  exact (fcmpLeaf_ge_zero_iff
                                                                    hljF).mp
                                                                    (by rw [← hloElem]; assumption)
                                                              · ftactic => exact hSt3
                                                        · -- Entry of R1_cond1
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic =>
                                                                intro _
                                                                left
                                                                have hlt :=
                                                                  (fcmpLeaf_eq_rat_lt hvhiF
                                                                    (b := pb.lpWs[j.toNat]'hjLp)
                                                                    (by rw [hlpElem]; exact hCj.1)
                                                                    ).mp (by assumption)
                                                                rw [hlpElem, hCj.2.1] at hlt
                                                                exact hlt
                                                            · ftactic =>
                                                                intro hhjF
                                                                right
                                                                exact (fcmpLeaf_le_zero_iff hhjF).mp
                                                                  (by rw [← hhiElem]; assumption)
                                                            · ftactic => exact hSt3
                                                    · ftactic => exact hSt3
                                                    · ftactic => exact hSt3
                                          · ftactic => exact hSt3
                                          · ftactic => exact hSt3
                                  · -- `iv_dot_f64` returned `false`
                                    ftactic => exact hSt3
              · -- `screen_out[j] != ACTIVE`
                ftactic => exact ⟨scr2, out2, hInv2, hOut2, hm2⟩
      · -- Exit Loop 1 (`j = g1`)
        ftactic => exact ⟨scr2, out2, hInv2, hOut2, hm2⟩

/-! ## 7. Block Dispatcher (`dispatch_wp`) & Main WP Theorem (`bwen_cert_screen_wp`) -/

private theorem dispatch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr g0 g1 gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {scrBs0 : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {J : Cont []} {ml : Mem 64}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    (hVal : ValidatedProb ps pb P)
    (hthetaL : thetaWs.length = P.n) (hcnL : colNormWs.length = P.p)
    (gF : Fin P.effNg) (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hkd : (P.ng = 0 → kd = 0#32) ∧ (P.ng > 0 → decodeBlockKind kd.toNat = some (P.gKind gF)))
    (hgw : f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight gF)
    (hSt : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R ml)
    (hJ : ∀ m', ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m' → J () m') :
    wp Γ Q X
      (dispatchSub probPtr thetaPtr colNormPtr screenPtr outPtr
        ps.n out0.rad_hi g0 g1 kd gw (J, ())) ml := by
  unfold dispatchSub
  fjoin0_same
  · -- Branch 1: `BWEN` or `gw == 0.0`
    fsplit_wp (bwen_branch_wp hAddLo hAddHi hSubLo hMulLo hMulHi hDot
      hVal hthetaL hcnL hg01 hg1p hSt hJ)
  · -- Entry of `kd == 0 || gw == 0.0`
    sym =>
      fsteps_nogrp
      ftactic =>
        have hNotTier1 : ¬(∀ g' : Fin P.effNg, P.gKind g' = .bwen ∨ P.gWeight g' = 0) :=
          not_tier1_of_non_bwen gF hkd hgw (by assumption) (by assumption)
        have hMS : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
            screenPtr outPtr out0 R ml :=
          memSafeState_of_screenState hSt
        fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
          screenPtr scrBs0 outPtr out0 R)
        · rename_i ml1 hSt1
          exact hJ ml1 hSt1
        · rename_i Jelse hJelse
          sym =>
            fsteps_nogrp
            · -- Branch 2: `GROUP_SGL`
              ftactic =>
                fsplit_wp (group_sgl_branch_wp hAddHi hSubLo hSubHi hMulHi hSqrtHi hDot
                  hVal hthetaL hcnL hg01 hg1p hMS
                  (fun m' hm' => hJelse m' (screenState_of_memSafe_not_tier1 hNotTier1 hm')))
            · -- `else if (kd == ELITIST)`
              ftactic =>
                fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                  screenPtr scrBs0 outPtr out0 R)
                · rename_i ml1 hSt1
                  exact hJelse ml1 hSt1
                · rename_i Jel hJel
                  sym =>
                    fsteps_nogrp
                    · -- Branch 3: `ELITIST`
                      ftactic =>
                        fsplit_wp (elitist_branch_wp hAddHi hSubLo hSubHi hMulHi hDot hPure
                          hVal hthetaL hcnL hg01 hg1p hMS
                          (fun m' hm' => hJel m' (screenState_of_memSafe_not_tier1 hNotTier1 hm')))
                    · ftactic => exact hSt

/-- `bwen_cert_screen` satisfies `bwenCertScreenSpec`: preserves `out.{D_lo, P_hi, gap_hi, rad_hi,
certified, errCode}`, writes `out.screenedCount = cnt`, and proves full Tier-1 Gap-Safe screening
soundness (`ScreenFlagsSound`). -/
public theorem bwen_cert_screen_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec) :
    ∀ xs m Q X, bwenCertScreenSpec xs m Q X → Func.wp Γ bwen_cert_screen_body xs m Q X := by
  rintro ⟨probPtr, thetaPtr, colNormPtr, screenPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, colNormWs, scrBs, out0, R, hm, hVal, hthetaL, hcnL, hscrL, hQ⟩
  unfold Func.wp bwen_cert_screen_body
  dsimp only
  have hPn := hVal.1
  have hPp := hVal.2.1
  have hPng := hVal.2.2.1
  have hGpos := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGzero := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hGrpLens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnM := P.hn.2; have hpM := P.hp.2; unfold bwenMaxDim at hnM hpM
  dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords,
    BwenCertOutMem, BwenCertOutStruct.toWords] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Join for early-return path (`!iv_is_finite(rad_hi) || !(rad_hi >= 0.0)`)
      fjoin0_same
      · -- Early-return body: count non-active `screen_out[0..p)`, write `out->screened_count`
        floop_inv (inv := fun (cnt, j, _) m' => m' = mem ∧ j.toNat ≤ P.p)
          (μ := fun (_, j, _) => P.p - j.toNat)
        · fjump
          exact ⟨rfl, Nat.zero_le _⟩
        · rename_i J ih hjLe
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hjLt : j.toNat < scrBs.length := by omega
                have hj1 := bv64_add1_toNat j (by omega)
                fjoin_same
                · sym =>
                    fsteps_nogrp
                    · ftactic => rw [hj1]; omega
                    · ftactic => exact ⟨rfl, by rw [hj1]; omega⟩
                · sym => fsteps_nogrp
            · ftactic =>
                sym =>
                  fsteps_nogrp
                  tactic =>
                    refine hQ cnt scrBs { out0 with screenedCount := cnt } _ hscrL
                      rfl rfl rfl rfl rfl rfl rfl ?_
                      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS => hS)
                    dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords,
                      BwenCertOutMem, BwenCertOutStruct.toWords]
                    framecalc
      · -- Entry: branch on `!iv_is_finite(rad_hi) || !(rad_hi >= 0.0)`
        sym =>
          fsteps_nogrp
          ftactic =>
            -- Main path: `ng = bwen_eff_n_groups(prob)`
            fjoin_same (fun (ng, _) => ng.toNat = P.effNg)
            · rename_i ng hngEq
              -- Outer loop `while (g < ng)`
              floop_inv
                (inv := fun (g, _) ml => g.toNat ≤ P.effNg ∧
                  ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                    screenPtr scrBs outPtr out0 R ml)
                (μ := fun (g, _) => P.effNg - g.toNat)
              · fjump
                exact ⟨Nat.zero_le _, scrBs, out0,
                  screenInv_refl P thetaWs colNormWs out0.rad_hi scrBs hscrL,
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hm⟩
              · rename_i Jg ml ihg hgLe hSt
                obtain ⟨scrL, outL, hInvL, hOutL, hmL⟩ := hSt
                dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                  BwenCertOutMem, BwenCertOutStruct.toWords] at hmL
                sym =>
                  fsteps_nogrp
                  · -- Loop G body (`g < ng`)
                    ftactic =>
                      have hgLt : g.toNat < P.effNg := by
                        have hlt : g.toNat < ng.toNat := hc
                        dsimp only [UnifiedProb.effNg] at hngEq ⊢; omega
                      let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
                      have hg1 : (g + 1).toNat = g.toNat + 1 := bv64_add1_toNat g (by
                        have := P.hng; unfold UnifiedProb.effNg at hgLt; split at hgLt <;> omega)
                      have hGrpArrs : ps.nGroups ≠ 0#64 →
                          P.ng > 0 ∧ P.effNg = P.ng ∧
                          pb.gPtrWs.length = P.ng + 1 ∧
                          pb.gKindWs.length = P.ng ∧
                          pb.gWws.length = P.ng := fun hne => by
                        have hpos : P.ng > 0 := by
                          have : ps.nGroups.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
                          omega
                        have hne0 : (P.ng == 0) = false := beq_false_of_ne (by omega)
                        obtain ⟨h1, h2, h3⟩ := hGrpLens hpos
                        exact ⟨hpos, by unfold UnifiedProb.effNg; simp [hne0], h1, h2, h3⟩
                      -- Join 1: `g0 = bwen_grp_start(prob, g)`
                      fjoin_same (fun (g0, _) => g0.toNat = P.g0 gF)
                      · rename_i g0 hg0Eq
                        -- Join 2: `g1 = bwen_grp_end(prob, g)`
                        fjoin_same (fun (g1, _) => g1.toNat = P.g1 gF)
                        · rename_i g1 hg1Eq
                          have hg01 : g0.toNat ≤ g1.toNat :=
                            Nat.le_of_lt (by rw [hg0Eq, hg1Eq]; exact P.hgPtrMono gF)
                          have hg1p : g1.toNat ≤ P.p := by
                            rw [hg1Eq]; exact P.g1_le_p gF
                          -- Join 3: `kd = bwen_grp_kind(prob, g)`
                          fjoin_same (fun (kd, _) =>
                            (P.ng = 0 → kd = 0#32) ∧
                            (P.ng > 0 → decodeBlockKind kd.toNat = some (P.gKind gF)))
                          · rename_i kd hkd0 hkdPos
                            -- Join 4: `gw = bwen_grp_weight(prob, g)`
                            fjoin_same (fun (gw, _) =>
                              f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight gF)
                            · rename_i gw hgwFin hgwVal
                              -- Join 5: merge all 3 block branches before `g = g + 1; jump Jg`
                              fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs
                                colNormPtr colNormWs screenPtr scrBs outPtr out0 R)
                              · rename_i ml1 hSt1
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hg1]; exact Nat.sub_lt_sub_left hgLt (by omega)
                                  · ftactic => exact ⟨by rw [hg1]; omega, hSt1⟩
                              · -- Dispatch: `if (kd == 0 || gw == 0.0) ... else ...`
                                rename_i J5 hJ5
                                fsplit_wp (dispatch_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
                                  hSqrtHi hDot hPure hVal hthetaL hcnL gF hg01 hg1p
                                  ⟨hkd0, hkdPos⟩ ⟨hgwFin, hgwVal⟩
                                  ⟨scrL, outL, hInvL, hOutL, hmL⟩ hJ5)
                            · -- Compute `gw = bwen_grp_weight(prob, g)`
                              by_cases hng0 : ps.nGroups = 0#64
                              · have hP0 : P.ng = 0 := by rw [← hPng, hng0]; rfl
                                have hgw0 := ((hGzero hP0).2.2 gF).2
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact ⟨f64IsFinite_zero, by
                                      rw [show (0 : BitVec 64) = 0#64 from rfl, f64ValRat_zero,
                                        hgw0]⟩
                              · obtain ⟨hpos, heff, _, _, hgwL⟩ := hGrpArrs hng0
                                simp only [hng0, ↓reduceIte] at hmL
                                have hgWlt : g.toNat < pb.gWws.length := by omega
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    have hG := (hGpos hpos).2 gF
                                    rw [getElem_eq_getD pb.gWws 0#64 hgWlt rfl]
                                    exact hG.2
                          · -- Compute `kd = bwen_grp_kind(prob, g)`
                            by_cases hng0 : ps.nGroups = 0#64
                            · have hP0 : P.ng = 0 := by rw [← hPng, hng0]; rfl
                              sym =>
                                fsteps_nogrp
                                ftactic => exact ⟨fun _ => rfl, fun h => by omega⟩
                            · obtain ⟨hpos, heff, _, hgkL, _⟩ := hGrpArrs hng0
                              simp only [hng0, ↓reduceIte] at hmL
                              have hgKlt : g.toNat < pb.gKindWs.length := by omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  have hG := (hGpos hpos).2 gF
                                  rw [getElem_eq_getD pb.gKindWs 0#32 hgKlt rfl]
                                  exact ⟨fun h => by omega, fun _ => hG.1⟩
                        · -- Compute `g1 = bwen_grp_end(prob, g)`
                          by_cases hng0 : ps.nGroups = 0#64
                          · have hP0 : P.ng = 0 := by rw [← hPng, hng0]; rfl
                            have hlast := (hGzero hP0).2.1
                            have hg0z : g.toNat = 0 := by
                              have : P.effNg = 1 := by unfold UnifiedProb.effNg; simp [hP0]
                              omega
                            have hEqF : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
                              apply Fin.ext; simp [gF, hg0z, UnifiedProb.effNg, hP0]
                            sym =>
                              fsteps_nogrp
                              ftactic => unfold UnifiedProb.g1; rw [hEqF, hlast, hPp]
                          · obtain ⟨hpos, heff, hgpL, _, _⟩ := hGrpArrs hng0
                            simp only [hng0, ↓reduceIte] at hmL
                            have hgPlt : g.toNat + 1 < pb.gPtrWs.length := by omega
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                have hGp := (hGpos hpos).1 gF.succ
                                rw [setWidth64_toNat_32]
                                simp only [getElem_eq_getD pb.gPtrWs 0#32 hgPlt rfl]
                                exact hGp
                      · -- Compute `g0 = bwen_grp_start(prob, g)`
                        by_cases hng0 : ps.nGroups = 0#64
                        · have hP0 : P.ng = 0 := by rw [← hPng, hng0]; rfl
                          have h0 := (hGzero hP0).1
                          have hg0z : g.toNat = 0 := by
                            have : P.effNg = 1 := by unfold UnifiedProb.effNg; simp [hP0]
                            omega
                          have hEqF : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := by
                            apply Fin.ext; simp [gF, hg0z]
                          sym =>
                            fsteps_nogrp
                            ftactic => unfold UnifiedProb.g0; rw [hEqF, h0]; rfl
                        · obtain ⟨hpos, heff, hgpL, _, _⟩ := hGrpArrs hng0
                          simp only [hng0, ↓reduceIte] at hmL
                          have hgPlt : g.toNat < pb.gPtrWs.length := by omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hGp := (hGpos hpos).1 gF.castSucc
                              rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgPlt rfl]
                              exact hGp
                  · -- Loop G exit (`g = ng`): final counting loop `while (j < p)`
                    ftactic =>
                      floop_inv (inv := fun (cnt, j, _) m' => m' = ml ∧ j.toNat ≤ P.p)
                        (μ := fun (_, j, _) => P.p - j.toNat)
                      · fjump
                        exact ⟨rfl, Nat.zero_le _⟩
                      · rename_i Jf ihf hjLe
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hjLt : j.toNat < scrL.length := by rw [hInvL.1]; omega
                              have hj1 := bv64_add1_toNat j (by omega)
                              fjoin_same
                              · sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hj1]; omega
                                  · ftactic => exact ⟨rfl, by rw [hj1]; omega⟩
                              · sym => fsteps_nogrp
                          · ftactic =>
                              sym =>
                                fsteps_nogrp
                                tactic =>
                                  refine hQ cnt scrL { outL with screenedCount := cnt } _ hInvL.1
                                    hOutL.1 hOutL.2.1 hOutL.2.2.1 hOutL.2.2.2.1
                                    hOutL.2.2.2.2.1 hOutL.2.2.2.2.2 rfl ?_ ?_
                                  · dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords,
                                      BwenCertOutMem, BwenCertOutStruct.toWords]
                                    framecalc
                                  · intro loVal hiVal hlo hhi hcurv hbwen βstar
                                    dsimp only
                                    intro hBox hMin hThF hRadF hRadNN hSph hCN hScr0
                                    exact hInvL.2 loVal hiVal hlo hhi hcurv βstar
                                      ⟨hbwen, hBox, hMin, hThF, hRadF, hRadNN, hSph, hCN, hScr0⟩
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    have h0 : P.ng = 0 := by rw [← hPng, hc]; rfl
                    simp [h0]
                · ftactic =>
                    have hne : (P.ng == 0) = false := beq_false_of_ne (by
                      intro h; exact hc (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl)))
                    simp [hne, hPng]

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.CertScreen
