/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualHalfCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.ValidateProb
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.HalfCoordConj
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.PrimalUpper
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHi
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.DualLower
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.SglBisectAlpha
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.RescaleDual
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.CertScreen
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.CheckCert
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.ParseAndEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.DualRescaleCertComp`: Rescale & Cert Completeness + Checker `SegCert`s

Verifies Tier-1 (`P.ng = 0`) finite-box completeness for:
1. `bwen_rescale_kaczmarz_comp_wp` (`has_zero_lam_unb` stays `false`, Kaczmarz loop dead).
2. `bwen_rescale_compute_alpha_comp_wp` (`pure_zero_conj` becomes `false`, returns `1.0`).
3. `bwen_rescale_dual_for_beta_comp_wp` (copies `r`, scales by `1.0`, first retry succeeds!).
4. `bwen_check_cert_validated_comp_wp` (calls `bwen_primal_upper` + `bwen_dual_lower` +
   `f64_sub_hi` completeness, closes `gap_hi ≤ tol` via `DualGapTermination`, returns `true`!).
5. Packages `dualGapCheckerCoreCert` (8 fns) and `dualGapCheckerEntryCert` (13 fns) via
   `impl_of_specOr`, reusing all existing soundness proofs verbatim.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualRescaleCertComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.ValidateProb
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.HalfCoordConj
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHi
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.DualLower
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.SglBisectAlpha
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.RescaleDual
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.CertScreen
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.CheckCert
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.ParseAndEntry
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure Helpers & Shared Heap Views -/

private structure BoxP (P : Prop) : Prop where
  unbox : P

private theorem decodeLoBound_some_fin {w : BitVec 64} {r : Rat}
    (h : decodeLoBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; split at h <;> cases h

private theorem decodeHiBound_some_fin {w : BitVec 64} {r : Rat}
    (h : decodeHiBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; split at h <;> cases h

private def HelperMem (probPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R

private def RescaleMem (probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs thetaWs : List (BitVec 64))
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆
  (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
  array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R

private theorem helper_view_coord {probPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold HelperMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold Shield; exact sep_cast hm (by ac_rfl)

private theorem rescale_view_r_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆
      Shield (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold RescaleMem at hm; unfold Shield; exact sep_cast hm (by ac_rfl)

private theorem rescale_of_r_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs' : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs' ⋆
      Shield (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m) :
    RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' outL R m := by
  unfold Shield at hm; unfold RescaleMem; exact sep_cast hm (by ac_rfl)

private theorem rescale_view_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 thetaOutPtr thetaWs ⋆
      Shield (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold RescaleMem at hm; unfold Shield; exact sep_cast hm (by ac_rfl)

private theorem rescale_of_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs' : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 thetaOutPtr thetaWs' ⋆
      Shield (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m) :
    RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' outL R m := by
  unfold Shield at hm; unfold RescaleMem; exact sep_cast hm (by ac_rfl)

private theorem fmul_one_exact {x y : BitVec 64}
    (hxF : f64IsFinite x = true) (hxAbs : (f64ValRat x).abs ≤ pow2Z 950)
    (hRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FF0000000000000#64) (unpackFloat .d x)) y) :
    f64IsFinite y = true ∧ f64ValRat y = f64ValRat x := by
  obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow f64IsFinite_one hxF
  have heq : y = f64Mul 0x3FF0000000000000#64 x := floatResultRel_eq_pack_of_res_not_nan hRel hnan
  have h1x : (f64ValRat 0x3FF0000000000000#64 * f64ValRat x).abs ≤ pow2Z 950 := by
    rw [f64ValRat_one, show (1 : Rat) * f64ValRat x = f64ValRat x by grind]; exact hxAbs
  have hyFin : f64IsFinite (f64Mul 0x3FF0000000000000#64 x) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 h1x (by omega))
  have hnear := fmul_isNearestF64 f64IsFinite_one hxF hyFin
  have h := hnear.2 x hxF
  rw [f64ValRat_one, show (1 : Rat) * f64ValRat x = f64ValRat x by grind] at h
  have h0 : (f64ValRat x - f64ValRat x).abs = 0 := by
    rw [show f64ValRat x - f64ValRat x = 0 by grind, rat_abs_eq]; decide
  rw [h0, rat_abs_le_iff] at h
  exact ⟨heq ▸ hyFin, by rw [heq]; grind⟩

private theorem regime_M_rHat_le_422' {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_rHat ≤ pow2Z 422 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr R.hDims.2.2.2
  have hMr421 : R.M_r ≤ pow2Z 421 := by
    have hXB : R.M_X * R.M_β ≤ pow2Z 400 := by
      have hm := rat_mul_le_mul R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1
      rwa [← pow2Z_add] at hm
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg R.hMX R.hMβ) hp20 hXB
    rw [← pow2Z_add] at hm
    have h1 : pow2Z 200 ≤ pow2Z 420 := pow2Z_le_of_le (by omega)
    have h421 : pow2Z 421 = 2 * pow2Z 420 := pow2Z_add_one 420
    unfold BwenBoxRegime.M_r; have := R.hNoOverflow.2.1; grind
  have hpu : 12 * (p : Rat) * u64 ≤ 1 / 2 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by unfold u64; rw [← pow2Z_add]; rfl
    have h29 : 16 * pow2Z (-33) = pow2Z (-29) := by
      rw [show (-29 : Int) = ((4 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 4]; grind
    have hle := pow2Z_le_of_le (show (-29 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at hle
    have := pow2Z_pos (-33); grind
  have hm1 := Rat.mul_le_mul_of_nonneg_right hpu R.M_r_nonneg
  have hpe : 6 * (p : Rat) * eta64 ≤ pow2Z 420 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt eta64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
      unfold eta64; rw [← pow2Z_add]; rfl
    have h52 : 8 * pow2Z (-1055) = pow2Z (-1052) := by
      rw [show (-1052 : Int) = ((3 : Nat) : Int) + (-1055) by omega, pow2Z_add, pow2Z_ofNat_eq 3]
      grind
    have hle := pow2Z_le_of_le (show (-1052 : Int) ≤ 420 by omega)
    have := pow2Z_pos (-1055); grind
  have h422 : pow2Z 422 = 2 * pow2Z 421 := pow2Z_add_one 421
  have h421 : pow2Z 421 = 2 * pow2Z 420 := pow2Z_add_one 420
  have := pow2Z_pos 420; unfold BwenBoxRegime.M_rHat BwenBoxRegime.δ_rMax; grind

private theorem regime_res_abs_le' {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hBox : B.BoxFeas β) (i : Fin n) : (B.res β i).abs ≤ R.M_r := by
  unfold BwenProblem.res BwenProblem.matVec vecSub BwenBoxRegime.M_r
  have h1 := rat_abs_add_le (B.y i) (-(finSum fun j : Fin p => B.X i j * β j))
  rw [rat_abs_neg, show B.y i + -(finSum fun j : Fin p => B.X i j * β j) =
    B.y i - finSum fun j : Fin p => B.X i j * β j by grind] at h1
  have h2 : (finSum fun j : Fin p => B.X i j * β j).abs ≤ (p : Rat) * R.M_X * R.M_β := by
    have ha := finSum_abs_le_l1 (fun j : Fin p => B.X i j * β j); unfold l1Norm at ha
    have hb : finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ finSum (fun _ : Fin p =>
      R.M_X * R.M_β) := by
      refine finSum_le fun j => ?_; rw [rat_abs_mul]
      have hβj : (β j).abs ≤ R.M_β := by
        have ⟨hl, hh⟩ := hBox j; have ⟨hlB, hhB⟩ := R.hbox j; rw [rat_abs_le_iff] at hlB hhB ⊢
        grind
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) hβj
    rw [finSum_const] at hb
    have hmul : (p : Rat) * (R.M_X * R.M_β) = (p : Rat) * R.M_X * R.M_β := by grind
    grind
  have := R.hy i; grind

private theorem regime_theta_abs_le_M_rHat {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} {θ : RVec n} (hBox : B.BoxFeas β)
    (hθ : ∀ i : Fin n, (θ i - B.res β i).abs ≤ R.δ_r0) (i : Fin n) :
    (θ i).abs ≤ R.M_rHat := by
  have h1 := regime_res_abs_le' R hBox i
  have h2 := hθ i
  have htri := rat_abs_add_le (θ i - B.res β i) (B.res β i)
  rw [show θ i - B.res β i + B.res β i = θ i by grind] at htri
  have hδLe : R.δ_r0 ≤ R.δ_rMax := by
    unfold BwenBoxRegime.δ_r0 BwenBoxRegime.δ_rMax
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos))
      R.M_r_nonneg
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
    grind
  unfold BwenBoxRegime.M_rHat; grind

private theorem checkCert_sub_950 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} {θ : RVec n} {pHi dLo : Rat}
    (hBox : B.BoxFeas β) (hθ : ∀ i : Fin n, (θ i - B.res β i).abs ≤ R.δ_r0)
    (hpLo : B.obj β ≤ pHi) (hpHi : pHi ≤ B.obj β + R.E_primal_hi)
    (hdLo : B.dualObj θ - R.E_dual_lo ≤ dLo) (hdHi : dLo ≤ B.dualObj θ) :
    (pHi - dLo).abs ≤ pow2Z 950 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hnM := R.hDims.2.1; have hpM := R.hDims.2.2.2
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
  have hMrH422 := regime_M_rHat_le_422' R
  have hMr421 : R.M_r ≤ pow2Z 421 := by
    have hXB : R.M_X * R.M_β ≤ pow2Z 400 := by
      have hm := rat_mul_le_mul R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1
      rwa [← pow2Z_add] at hm
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg R.hMX R.hMβ) hp20 hXB
    rw [← pow2Z_add] at hm
    have h1 : pow2Z 200 ≤ pow2Z 420 := pow2Z_le_of_le (by omega)
    have h421 : pow2Z 421 = 2 * pow2Z 420 := pow2Z_add_one 420
    unfold BwenBoxRegime.M_r; have := R.hNoOverflow.2.1; grind
  have hMfit862 : R.M_fit ≤ pow2Z 862 := by
    have hm1 := rat_mul_le_mul R.M_r_nonneg R.M_r_nonneg hMr421 hMr421; rw [← pow2Z_add] at hm1
    have hm2 := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_r) hn20 hm1
    rwa [← pow2Z_add] at hm2
  have hMreg622 : R.M_reg ≤ pow2Z 622 := by
    have h1 := rat_mul_le_mul R.hMlam R.hMβ R.hNoOverflow.2.2.2.1 R.hNoOverflow.2.2.1
    rw [← pow2Z_add] at h1
    have hB2 : ratSq R.M_β ≤ pow2Z 400 := by
      have hm := rat_mul_le_mul R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1
      rwa [← pow2Z_add] at hm
    have h2 := rat_mul_le_mul R.hMρ (ratSq_nonneg R.M_β) R.hNoOverflow.2.2.2.2.1 hB2
    rw [← pow2Z_add] at h2
    have h400 : pow2Z 400 ≤ pow2Z 600 := pow2Z_le_of_le (by omega)
    have h601 : pow2Z 601 = 2 * pow2Z 600 := pow2Z_add_one 600
    have h3 := rat_mul_le_mul (Rat.natCast_nonneg (a := p))
      (by have := Rat.mul_nonneg R.hMlam R.hMβ; have :=
        Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β); grind)
      hp20 (by grind : R.M_lam * R.M_β + R.M_ρ * ratSq R.M_β ≤ pow2Z 601)
    rw [← pow2Z_add] at h3; exact Rat.le_trans h3 (pow2Z_le_of_le (by omega))
  have hMdfit866 : R.M_dfit ≤ pow2Z 866 := by
    have h1 := rat_mul_le_mul R.hMy R.M_rHat_nonneg R.hNoOverflow.2.1 hMrH422
    rw [← pow2Z_add] at h1
    have h2 := rat_mul_le_mul R.M_rHat_nonneg R.M_rHat_nonneg hMrH422 hMrH422
    rw [← pow2Z_add] at h2
    have h622 : pow2Z 622 ≤ pow2Z 844 := pow2Z_le_of_le (by omega)
    have h845 : pow2Z 845 = 2 * pow2Z 844 := pow2Z_add_one 844
    have h3 := rat_mul_le_mul (Rat.natCast_nonneg (a := n))
      (by have := Rat.mul_nonneg R.hMy R.M_rHat_nonneg; have := ratSq_nonneg R.M_rHat; grind)
      hn20 (by unfold ratSq; grind : R.M_y * R.M_rHat + ratSq R.M_rHat ≤ pow2Z 845)
    rw [← pow2Z_add] at h3; exact Rat.le_trans h3 (pow2Z_le_of_le (by omega))
  have hMconj868 : R.M_conj ≤ pow2Z 868 := by
    have hMdv : R.M_dual_v ≤ pow2Z 642 := by
      have h1 := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) R.hMX hn20 R.hNoOverflow.1
      rw [← pow2Z_add] at h1
      have h2 := rat_mul_le_mul (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX)
        R.M_rHat_nonneg h1 hMrH422
      rwa [← pow2Z_add] at h2
    have hlam : R.M_lam ≤ pow2Z 642 :=
      Rat.le_trans R.hNoOverflow.2.2.2.1 (pow2Z_le_of_le (by omega))
    have h643 : pow2Z 643 = 2 * pow2Z 642 := pow2Z_add_one 642
    have h1 := rat_mul_le_mul R.hMβ (by have := R.M_dual_v_nonneg; have := R.hMlam; grind)
      R.hNoOverflow.2.2.1 (by grind : R.M_dual_v + R.M_lam ≤ pow2Z 643)
    rw [← pow2Z_add] at h1
    have hB2 : ratSq R.M_β ≤ pow2Z 400 := by
      have hm := rat_mul_le_mul R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1
      rwa [← pow2Z_add] at hm
    have h2 := rat_mul_le_mul R.hMρ (ratSq_nonneg R.M_β) R.hNoOverflow.2.2.2.2.1 hB2
    rw [← pow2Z_add] at h2
    have h600 : pow2Z 600 ≤ pow2Z 843 := pow2Z_le_of_le (by omega)
    have h844 : pow2Z 844 = 2 * pow2Z 843 := pow2Z_add_one 843
    have h3 := rat_mul_le_mul (Rat.natCast_nonneg (a := p))
      (by have := Rat.mul_nonneg R.hMβ
            (by have := R.M_dual_v_nonneg; have := R.hMlam; grind : 0 ≤ R.M_dual_v + R.M_lam)
          have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β); grind)
      hp20 (by grind : R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β ≤ pow2Z 844)
    rw [← pow2Z_add] at h3; exact Rat.le_trans h3 (pow2Z_le_of_le (by omega))
  have hWeak := B.bwen_weak_duality hBox θ
  have hDiffNN : 0 ≤ pHi - dLo := by grind
  rw [rat_abs_eq (pHi - dLo), ite_eq_left hDiffNN]
  have hObjUb : B.obj β ≤ R.M_fit + R.M_reg := by
    have h1 : normSq (B.res β) ≤ R.M_fit := by
      unfold normSq BwenBoxRegime.M_fit; rw [← finSum_const (n := n)]
      refine finSum_le fun i => rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_eq R.M_r, ite_eq_left R.M_r_nonneg]; exact regime_res_abs_le' R hBox i)
    have h2 : finSum (fun c : Fin p => B.penCoord c (β c)) ≤ R.M_reg := by
      unfold BwenBoxRegime.M_reg; rw [← finSum_const (n := p)]
      refine finSum_le fun c => ?_
      have hβc : (β c).abs ≤ R.M_β := by
        have ⟨hl, hh⟩ := hBox c; have ⟨hlB, hhB⟩ := R.hbox c; rw [rat_abs_le_iff] at hlB hhB ⊢
        grind
      have hp0 : 0 ≤ ratPosPart (β c) ∧ ratPosPart (β c) ≤ R.M_β := by
        unfold ratPosPart; rw [rat_abs_le_iff] at hβc; split <;> grind
      have hn0 : 0 ≤ ratNegPart (β c) ∧ ratNegPart (β c) ≤ R.M_β := by
        unfold ratNegPart; rw [rat_abs_le_iff] at hβc; split <;> grind
      have hlpB := rat_mul_le_mul (R.hlamNN c).1 hp0.1 (R.hlam c).1 hp0.2
      have hlnB := rat_mul_le_mul (R.hlamNN c).2 hn0.1 (R.hlam c).2 hn0.2
      have hl1 : B.lamPos c * ratPosPart (β c) + B.lamNeg c * ratNegPart (β c) ≤
        R.M_lam * R.M_β := by
        unfold ratPosPart at hlpB ⊢; unfold ratNegPart at hlnB ⊢
        by_cases h0 : 0 ≤ β c
        · by_cases h0' : β c ≤ 0
          · have hz : β c = 0 := by grind
            rw [hz]; simp only [Rat.le_refl, ↓reduceIte]; have := Rat.mul_nonneg R.hMlam R.hMβ
            grind
          · simp only [h0, h0', ↓reduceIte] at hlpB ⊢; grind
        · have h0' : β c ≤ 0 := by grind
          simp only [h0, h0', ↓reduceIte] at hlnB ⊢; grind
      have hb2 : ratSq (β c) ≤ ratSq R.M_β :=
        rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq R.M_β, ite_eq_left R.hMβ]; exact hβc)
      have hrB := rat_mul_le_mul (B.hrho c) (ratSq_nonneg (β c)) (R.hrhoHi c) hb2
      have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)
      unfold BwenProblem.penCoord; grind
    have := normSq_nonneg (B.res β); unfold BwenProblem.obj; grind
  have hθBd := fun i => regime_theta_abs_le_M_rHat R hBox hθ i
  have hDualAbs : (B.dualObj θ).abs ≤ R.M_dfit + R.M_conj := by
    have hDot : (dot B.y θ).abs ≤ (n : Rat) * R.M_y * R.M_rHat := by
      unfold dot; have ha := finSum_abs_le_l1 (fun i : Fin n => B.y i * θ i); unfold l1Norm at ha
      have hb : finSum (fun i : Fin n => (B.y i * θ i).abs) ≤ finSum (fun _ : Fin n =>
        R.M_y * R.M_rHat) := by
        refine finSum_le fun i =>
          by
            rw [rat_abs_mul]
            exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hy i) (hθBd i)
      rw [finSum_const] at hb
      have hmul : (n : Rat) * (R.M_y * R.M_rHat) = (n : Rat) * R.M_y * R.M_rHat := by grind
      grind
    have hNorm : normSq θ ≤ (n : Rat) * ratSq R.M_rHat := by
      unfold normSq; rw [← finSum_const (n := n)]
      refine finSum_le fun i =>
        rat_sq_le_sq_of_abs_le
          (by rw [rat_abs_eq R.M_rHat, ite_eq_left R.M_rHat_nonneg]; exact hθBd i)
    have hConj : (finSum (fun c : Fin p => B.conjCoord c (B.xtVec θ c))).abs ≤ R.M_conj := by
      have ha := finSum_abs_le_l1 (fun c : Fin p => B.conjCoord c (B.xtVec θ c))
      unfold l1Norm at ha
      have hb : finSum (fun c : Fin p => (B.conjCoord c (B.xtVec θ c)).abs) ≤
          finSum (fun _ : Fin p => R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) := by
        refine finSum_le fun c => ?_
        obtain ⟨z, hzBox, hzEq⟩ := B.conjCoord_attained c (B.xtVec θ c)
        have hzAbs : z.abs ≤ R.M_β := by
          have ⟨hl, hh⟩ := R.hbox c; rw [rat_abs_le_iff] at hl hh ⊢; grind
        have hvAbs : (B.xtVec θ c).abs ≤ R.M_dual_v := by
          unfold BwenProblem.xtVec BwenProblem.col dot BwenBoxRegime.M_dual_v
          have h1 := finSum_abs_le_l1 (fun i : Fin n => B.X i c * θ i); unfold l1Norm at h1
          have h2 : finSum (fun i : Fin n => (B.X i c * θ i).abs) ≤
              finSum (fun _ : Fin n => R.M_X * R.M_rHat) :=
            finSum_le fun i =>
              by
                rw [rat_abs_mul]
                exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i c) (hθBd i)
          rw [finSum_const] at h2
          have hmul : (n : Rat) * (R.M_X * R.M_rHat) = (n : Rat) * R.M_X * R.M_rHat := by grind
          grind
        have hvz : (B.xtVec θ c * z).abs ≤ R.M_β * R.M_dual_v := by
          rw [rat_abs_mul]
          have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hvAbs hzAbs; grind
        have hpenNN : 0 ≤ B.penCoord c z := by
          have hp0 : 0 ≤ ratPosPart z := by unfold ratPosPart; split <;> grind
          have hn0 : 0 ≤ ratNegPart z := by unfold ratNegPart; split <;> grind
          have := Rat.mul_nonneg (R.hlamNN c).1 hp0; have := Rat.mul_nonneg (R.hlamNN c).2 hn0
          have :=
            Rat.mul_nonneg (rat_div_nonneg (B.hrho c) (by decide : (0 : Rat) < 2)) (ratSq_nonneg z)
          unfold BwenProblem.penCoord; grind
        have hpenUb : B.penCoord c z ≤ R.M_β * R.M_lam + R.M_ρ * ratSq R.M_β := by
          have hp0 : 0 ≤ ratPosPart z ∧ ratPosPart z ≤ R.M_β := by
            unfold ratPosPart; rw [rat_abs_le_iff] at hzAbs; split <;> grind
          have hn0 : 0 ≤ ratNegPart z ∧ ratNegPart z ≤ R.M_β := by
            unfold ratNegPart; rw [rat_abs_le_iff] at hzAbs; split <;> grind
          have hlpB := rat_mul_le_mul (R.hlamNN c).1 hp0.1 (R.hlam c).1 hp0.2
          have hlnB := rat_mul_le_mul (R.hlamNN c).2 hn0.1 (R.hlam c).2 hn0.2
          have hl1 : B.lamPos c * ratPosPart z + B.lamNeg c * ratNegPart z ≤ R.M_lam * R.M_β := by
            unfold ratPosPart at hlpB ⊢; unfold ratNegPart at hlnB ⊢
            by_cases h0 : 0 ≤ z
            · by_cases h0' : z ≤ 0
              · have hz0 : z = 0 := by grind
                rw [hz0]; simp only [Rat.le_refl, ↓reduceIte]; have := Rat.mul_nonneg R.hMlam R.hMβ
                grind
              · simp only [h0, h0', ↓reduceIte] at hlpB ⊢; grind
            · have h0' : z ≤ 0 := by grind
              simp only [h0, h0', ↓reduceIte] at hlnB ⊢; grind
          have hz2 : ratSq z ≤ ratSq R.M_β :=
            rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq R.M_β, ite_eq_left R.hMβ]; exact hzAbs)
          have hrB := rat_mul_le_mul (B.hrho c) (ratSq_nonneg z) (R.hrhoHi c) hz2
          have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)
          unfold BwenProblem.penCoord; grind
        have htri := rat_abs_add_le (B.xtVec θ c * z) (-B.penCoord c z)
        rw [rat_abs_neg, show B.xtVec θ c * z + -B.penCoord c z =
          B.xtVec θ c * z - B.penCoord c z by grind,
          rat_abs_eq (B.penCoord c z), ite_eq_left hpenNN] at htri
        rw [hzEq]; grind
      rw [finSum_const] at hb; unfold BwenBoxRegime.M_conj; grind
    have hnsNN := normSq_nonneg θ
    unfold BwenProblem.dualObj BwenBoxRegime.M_dfit
    rw [rat_abs_le_iff] at hDot hConj ⊢; grind
  -- Bound `E_primal_hi ≤ pow2Z 864` and `E_dual_lo ≤ pow2Z 872`
  have hEp864 : R.E_primal_hi ≤ pow2Z 864 := by
    have hnp : (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 ≤ pow2Z 42 := by
      have hm :=
        rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p)) hn20 hp20
      rw [← pow2Z_add] at hm
      have h1 : (n : Rat) ≤ pow2Z 40 := Rat.le_trans hn20 (pow2Z_le_of_le (by omega))
      have h2 : (p : Rat) ≤ pow2Z 40 := Rat.le_trans hp20 (pow2Z_le_of_le (by omega))
      have h3 : (1 : Rat) ≤ pow2Z 40 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have h42 : pow2Z 42 = 4 * pow2Z 40 := by
        rw [show (42 : Int) = 41 + 1 by omega, pow2Z_add_one,
            show (41 : Int) = 40 + 1 by omega, pow2Z_add_one]; grind
      grind
    have h512u : 512 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * u64 ≤ 1 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hnp (Rat.le_of_lt u64_pos)
      have h9 : 512 * (pow2Z 42 * u64) = pow2Z (-2) := by
        unfold u64; rw [← pow2Z_add, show (42 : Int) + (-53) = -11 by omega,
          show (-2 : Int) = ((9 : Nat) : Int) + (-11) by omega, pow2Z_add, pow2Z_ofNat_eq 9]; grind
      have hle := pow2Z_le_of_le (show (-2 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
    have h512u1 : 512 * ((n : Rat) + (p : Rat) + 1) * u64 ≤ 1 := by
      have hnp1 : (n : Rat) + (p : Rat) + 1 ≤
        (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 := by
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p)); grind
      have hm := Rat.mul_le_mul_of_nonneg_right hnp1 (Rat.le_of_lt u64_pos); grind
    have hT1 := Rat.mul_le_mul_of_nonneg_right h512u1
      (by have := R.M_fit_nonneg; have := R.M_reg_nonneg; grind : 0 ≤ R.M_fit + R.M_reg)
    have hT2 : 512 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ +
      1) * eta64 ≤
        pow2Z 862 := by
      have hR : R.M_r + R.M_ρ + 1 ≤ pow2Z 423 := by
        have h1 : R.M_ρ ≤ pow2Z 421 :=
          Rat.le_trans R.hNoOverflow.2.2.2.2.1 (pow2Z_le_of_le (by omega))
        have h2 : (1 : Rat) ≤ pow2Z 421 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have h423 : pow2Z 423 = 4 * pow2Z 421 := by
          rw [show (423 : Int) = 422 + 1 by omega, pow2Z_add_one,
              show (422 : Int) = 421 + 1 by omega, pow2Z_add_one]; grind
        have := pow2Z_pos 421; grind
      have hm1 := rat_mul_le_mul
        (by have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
            have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p))
            grind : 0 ≤ (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1)
        (by have := R.M_r_nonneg; have := R.hMρ; grind : 0 ≤ R.M_r + R.M_ρ + 1) hnp hR
      rw [← pow2Z_add] at hm1
      have hm2 := Rat.mul_le_mul_of_nonneg_right hm1 (Rat.le_of_lt eta64_pos)
      have h9 : 512 * (pow2Z (42 + 423) * eta64) = pow2Z (-601) := by
        unfold eta64; rw [← pow2Z_add, show (42 : Int) + 423 + (-1075) = -610 by omega,
          show (-601 : Int) =
            ((9 : Nat) : Int) + (-610) by omega, pow2Z_add, pow2Z_ofNat_eq 9]; grind
      have hle := pow2Z_le_of_le (show (-601 : Int) ≤ 862 by omega); grind
    have h622 : pow2Z 622 ≤ pow2Z 862 := pow2Z_le_of_le (by omega)
    have h864 : pow2Z 864 = 4 * pow2Z 862 := by
      rw [show (864 : Int) = 863 + 1 by omega, pow2Z_add_one,
          show (863 : Int) = 862 + 1 by omega, pow2Z_add_one]; grind
    have := pow2Z_pos 862; unfold BwenBoxRegime.E_primal_hi; grind
  have hEd872 : R.E_dual_lo ≤ pow2Z 872 := by
    have h128nu : 128 * ((n : Rat) + 1) * u64 ≤ 1 := by
      have h1 : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
        rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hm :=
        Rat.mul_le_mul_of_nonneg_right (by grind : (n : Rat) + 1 ≤
        2 * pow2Z ((20 : Nat) : Int)) (Rat.le_of_lt u64_pos)
      have hpow : 128 * (2 * pow2Z ((20 : Nat) : Int) * u64) = pow2Z (-25) := by
        unfold u64; rw [show 128 * (2 * pow2Z ((20 : Nat) : Int) * pow2Z (-53)) =
          256 * (pow2Z ((20 : Nat) : Int) * pow2Z (-53)) by grind, ← pow2Z_add,
          show ((20 : Nat) : Int) + (-53) = -33 by omega,
          show (-25 : Int) = ((8 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 8]; grind
      have hle := pow2Z_le_of_le (show (-25 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
    have h64pu : 64 * ((p : Rat) + 1) * u64 ≤ 1 := by
      have h1 : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
        rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hm :=
        Rat.mul_le_mul_of_nonneg_right (by grind : (p : Rat) + 1 ≤
        2 * pow2Z ((20 : Nat) : Int)) (Rat.le_of_lt u64_pos)
      have hpow : 64 * (2 * pow2Z ((20 : Nat) : Int) * u64) = pow2Z (-26) := by
        unfold u64; rw [show 64 * (2 * pow2Z ((20 : Nat) : Int) * pow2Z (-53)) =
          128 * (pow2Z ((20 : Nat) : Int) * pow2Z (-53)) by grind, ← pow2Z_add,
          show ((20 : Nat) : Int) + (-53) = -33 by omega,
          show (-26 : Int) = ((7 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 7]; grind
      have hle := pow2Z_le_of_le (show (-26 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
    have hT1 := Rat.mul_le_mul_of_nonneg_right h128nu R.M_dfit_nonneg
    have hT3 := Rat.mul_le_mul_of_nonneg_right h64pu R.M_conj_nonneg
    have hT2 : 2 * (p : Rat) * R.δ_conj ≤ pow2Z 868 := by
      have hnnU : (n : Rat) * (n : Rat) * u64 ≤ 1 := by
        have hm :=
          rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n)) hn20 hn20
        rw [← pow2Z_add] at hm
        have hm2 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt u64_pos)
        have hpow : pow2Z (((20 : Nat) : Int) + ((20 : Nat) : Int)) * u64 = pow2Z (-13) := by
          unfold u64; rw [← pow2Z_add]; rfl
        have hle := pow2Z_le_of_le (show (-13 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
      have hδdv630 : R.δ_dual_v ≤ pow2Z 630 := by
        have hXM : R.M_X * R.M_rHat ≤ pow2Z 622 := by
          have hm := rat_mul_le_mul R.hMX R.M_rHat_nonneg R.hNoOverflow.1 hMrH422
          rwa [← pow2Z_add] at hm
        have hSum : (R.M_X + R.M_rHat + 1) * pow2Z (-537) ≤ pow2Z 622 := by
          have h1 : R.M_X ≤ pow2Z 422 := Rat.le_trans R.hNoOverflow.1 (pow2Z_le_of_le (by omega))
          have h2 : (1 : Rat) ≤ pow2Z 422 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have h424 : pow2Z 424 = 4 * pow2Z 422 := by
            rw [show (424 : Int) = 423 + 1 by omega, pow2Z_add_one,
                show (423 : Int) = 422 + 1 by omega, pow2Z_add_one]; grind
          have h537 : pow2Z (-537) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have hm := Rat.mul_le_mul_of_nonneg_left h537
            (by have := R.hMX; have := R.M_rHat_nonneg; grind : 0 ≤ R.M_X + R.M_rHat + 1)
          have hle := pow2Z_le_of_le (show (424 : Int) ≤ 622 by omega); have := pow2Z_pos 422; grind
        have hA := Rat.mul_le_mul_of_nonneg_right hnnU (Rat.mul_nonneg R.hMX R.M_rHat_nonneg)
        have hB := Rat.mul_le_mul_of_nonneg_right hnnU
          (Rat.mul_nonneg (by
            have := R.hMX; have := R.M_rHat_nonneg; grind : 0 ≤ R.M_X + R.M_rHat + 1)
            (Rat.le_of_lt (pow2Z_pos (-537))))
        have hC : (n : Rat) * eta64 ≤ pow2Z 622 := by
          have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
          have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
            unfold eta64; rw [← pow2Z_add]; rfl
          exact Rat.le_trans (hpow ▸ hm) (pow2Z_le_of_le (by omega))
        have h630 : pow2Z 630 = 256 * pow2Z 622 := by
          rw [show (630 : Int) = ((8 : Nat) : Int) + 622 by omega, pow2Z_add, pow2Z_ofNat_eq 8]
          grind
        have := pow2Z_pos 622; unfold BwenBoxRegime.δ_dual_v; grind
      have hδc840 : R.δ_conj ≤ pow2Z 840 := by
        have h1 : 4 * R.M_β * R.δ_dual_v ≤ pow2Z 832 := by
          have hm := rat_mul_le_mul R.hMβ R.δ_dual_v_nonneg R.hNoOverflow.2.2.1 hδdv630
          rw [← pow2Z_add] at hm
          have h832 : pow2Z 832 = 4 * pow2Z 830 := by
            rw [show (832 : Int) = 831 + 1 by omega, pow2Z_add_one,
                show (831 : Int) = 830 + 1 by omega, pow2Z_add_one]; grind
          grind
        have h2 : 128 * u64 * (R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) ≤
          pow2Z 832 := by
          have h128u : 128 * u64 = pow2Z (-46) := by
            unfold u64; rw [show (-46 : Int) = ((7 : Nat) : Int) + (-53) by omega,
              pow2Z_add, pow2Z_ofNat_eq 7]; grind
          have hMdv : R.M_dual_v ≤ pow2Z 642 := by
            have h1' := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) R.hMX hn20 R.hNoOverflow.1
            rw [← pow2Z_add] at h1'
            have h2' := rat_mul_le_mul (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX)
              R.M_rHat_nonneg h1' hMrH422
            rwa [← pow2Z_add] at h2'
          have hlam : R.M_lam ≤ pow2Z 642 :=
            Rat.le_trans R.hNoOverflow.2.2.2.1 (pow2Z_le_of_le (by omega))
          have h643 : pow2Z 643 = 2 * pow2Z 642 := pow2Z_add_one 642
          have hA := rat_mul_le_mul R.hMβ (by have := R.M_dual_v_nonneg; have := R.hMlam; grind)
            R.hNoOverflow.2.2.1 (by grind : R.M_dual_v + R.M_lam ≤ pow2Z 643)
          rw [← pow2Z_add] at hA
          have hB2 : ratSq R.M_β ≤ pow2Z 400 := by
            have hm := rat_mul_le_mul R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1
            rwa [← pow2Z_add] at hm
          have hB := rat_mul_le_mul R.hMρ (ratSq_nonneg R.M_β) R.hNoOverflow.2.2.2.2.1 hB2
          rw [← pow2Z_add] at hB
          have h600 : pow2Z 600 ≤ pow2Z 843 := pow2Z_le_of_le (by omega)
          have h844 : pow2Z 844 = 2 * pow2Z 843 := pow2Z_add_one 843
          have hm := Rat.mul_le_mul_of_nonneg_left
            (by grind : R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β ≤ pow2Z 844)
            (by have := u64_pos; grind : 0 ≤ 128 * u64)
          rw [h128u, ← pow2Z_add] at hm; rw [h128u]
          exact Rat.le_trans hm (pow2Z_le_of_le (show (-46 : Int) + 844 ≤ 832 by omega))
        have h3 : 128 * (R.M_β + R.M_ρ + 1) * eta64 ≤ pow2Z 832 := by
          have h128e : 128 * eta64 = pow2Z (-1068) := by
            unfold eta64; rw [show (-1068 : Int) = ((7 : Nat) : Int) + (-1075) by omega,
              pow2Z_add, pow2Z_ofNat_eq 7]; grind
          have h1' : (1 : Rat) ≤ pow2Z 200 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have h202 : pow2Z 202 = 4 * pow2Z 200 := by
            rw [show (202 : Int) = 201 + 1 by omega, pow2Z_add_one,
                show (201 : Int) = 200 + 1 by omega, pow2Z_add_one]; grind
          have hm := Rat.mul_le_mul_of_nonneg_right
            (by have := R.hNoOverflow.2.2.1; have := R.hNoOverflow.2.2.2.2.1; grind :
              R.M_β + R.M_ρ + 1 ≤ pow2Z 202) (by have := eta64_pos; grind : 0 ≤ 128 * eta64)
          have hrew : (R.M_β + R.M_ρ + 1) * (128 * eta64) = 128 * (R.M_β + R.M_ρ + 1) * eta64 := by
            grind
          rw [hrew, h128e, ← pow2Z_add] at hm; exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
        have h4 : 128 * pow2Z (-870) ≤ pow2Z 832 := by
          have h7 : 128 * pow2Z (-870) = pow2Z (-863) := by
            rw [show (-863 : Int) =
              ((7 : Nat) : Int) + (-870) by omega, pow2Z_add, pow2Z_ofNat_eq 7]; grind
          rw [h7]; exact pow2Z_le_of_le (by omega)
        have h834 : pow2Z 834 = 4 * pow2Z 832 := by
          rw [show (834 : Int) = 833 + 1 by omega, pow2Z_add_one,
              show (833 : Int) = 832 + 1 by omega, pow2Z_add_one]; grind
        have hle := pow2Z_le_of_le (show (834 : Int) ≤ 840 by omega)
        have := pow2Z_pos 832; unfold BwenBoxRegime.δ_conj; grind
      have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p)) R.δ_conj_nonneg hp20 hδc840
      rw [← pow2Z_add] at hm
      have h861 : pow2Z 861 = 2 * pow2Z 860 := pow2Z_add_one 860
      have hle := pow2Z_le_of_le (show (861 : Int) ≤ 868 by omega); grind
    have hT4 : 128 * ((n : Rat) + (p : Rat) + 1) * eta64 ≤ pow2Z 868 := by
      have h1 : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
        rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hm := Rat.mul_le_mul_of_nonneg_right
        (by grind : (n : Rat) + (p : Rat) + 1 ≤
          4 * pow2Z ((20 : Nat) : Int)) (Rat.le_of_lt eta64_pos)
      have hpow : 128 * (4 * pow2Z ((20 : Nat) : Int) * eta64) = pow2Z (-1046) := by
        unfold eta64; rw [show 128 * (4 * pow2Z ((20 : Nat) : Int) * pow2Z (-1075)) =
          512 * (pow2Z ((20 : Nat) : Int) * pow2Z (-1075)) by grind, ← pow2Z_add,
          show ((20 : Nat) : Int) + (-1075) = -1055 by omega,
          show (-1046 : Int) =
            ((9 : Nat) : Int) + (-1055) by omega, pow2Z_add, pow2Z_ofNat_eq 9]; grind
      have hle := pow2Z_le_of_le (show (-1046 : Int) ≤ 868 by omega); grind
    have h866 : pow2Z 866 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h872 : pow2Z 872 = 16 * pow2Z 868 := by
      rw [show (872 : Int) = ((4 : Nat) : Int) + 868 by omega, pow2Z_add, pow2Z_ofNat_eq 4]; grind
    have := pow2Z_pos 868; unfold BwenBoxRegime.E_dual_lo; grind
  have h862 : pow2Z 862 ≤ pow2Z 872 := pow2Z_le_of_le (by omega)
  have h622 : pow2Z 622 ≤ pow2Z 872 := pow2Z_le_of_le (by omega)
  have h864 : pow2Z 864 ≤ pow2Z 872 := pow2Z_le_of_le (by omega)
  have h866 : pow2Z 866 ≤ pow2Z 872 := pow2Z_le_of_le (by omega)
  have h868 : pow2Z 868 ≤ pow2Z 872 := pow2Z_le_of_le (by omega)
  have h876 : pow2Z 876 = 16 * pow2Z 872 := by
    rw [show (876 : Int) = ((4 : Nat) : Int) + 872 by omega, pow2Z_add, pow2Z_ofNat_eq 4]; grind
  have hle := pow2Z_le_of_le (show (876 : Int) ≤ 950 by omega)
  have := pow2Z_pos 872; rw [rat_abs_le_iff] at hDualAbs; grind

/-! ## 2. `bwen_rescale_kaczmarz_comp_wp` (No-Op on Finite Box) -/

public theorem bwen_rescale_kaczmarz_comp_wp (Γ : Env) :
    ∀ xs m Q X, bwenRescaleKaczmarzCompSpec xs m Q X →
      Func.wp Γ bwen_rescale_kaczmarz_project_body xs m Q X := by
  rintro ⟨probPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, thetaWs, out0, Rm, hm, hVal, hNg0, _hthetaL, hQ⟩
  unfold Func.wp bwen_rescale_kaczmarz_project_body
  have hQp : BoxP (Q () mem) := ⟨hQ⟩; clear hQ
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq (hVal.2.2.1.trans hNg0)
  have hpM : P.p ≤ bwenMaxDim := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC := helper_view_coord (probPtr := probPtr) (thetaOutPtr := thetaOutPtr)
    (outPtr := outPtr) hm
  clear hm
  sym =>
    fsteps_nogrp
    fjoin_same (fun (ng : BitVec 64) => ng = 1#64)
    · fsteps_nogrp
      ftactic =>
        have hngEq : ng = 1#64 := (by assumption)
        subst hngEq
        refine wp_loop_inv_same (ts := [.bool, i64])
          (fun (hz, g, ()) => hz = false ∧ (g = 0#64 ∨ g = 1#64))
          (fun (_, g, ()) => 1 - g.toNat)
          (fun J2 hJ2 => by sym => fsteps; tactic => exact ⟨rfl, Or.inl rfl⟩)
          (fun J2 (hz, g, ()) ⟨hhz, hg01⟩ ih2 => ?_)
        subst hhz
        rcases hg01 with rfl | rfl
        · sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1 = 0#64)
                (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (g0, ()) hg0 => ?_)
              peel_blocks; dsimp only at hg0; subst hg0
              refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.p)
                (fun _ _ => by sym => fsteps; tactic => exact hPp) (fun _ (g1, ()) hg1 => ?_)
              peel_blocks; dsimp only at hg1
              refine wp_join_same_eb (ts := [i32]) (fun xs => xs.1 = 0#32)
                (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (kd, ()) hkd => ?_)
              peel_blocks; dsimp only at hkd; subst hkd
              refine wp_join_same_eb (ts := [f64]) (fun xs => xs.1 = 0#64)
                (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (gw, ()) hgw => ?_)
              peel_blocks; dsimp only at hgw; subst hgw
              sym =>
                fjoin_same (fun (hz' : Bool) => hz' = false)
                · ftactic =>
                    rename_i hz' hhz'; subst hhz'
                    sym =>
                      fsteps
                      · tactic => decide
                      · tactic => exact ⟨rfl, Or.inr rfl⟩
                · fjoin0_same
                  · ftactic =>
                      refine wp_loop_inv_same (ts := [.bool, i64])
                        (fun (hz3, j, ()) => hz3 = false ∧ j.toNat ≤ P.p)
                        (fun (_, j, ()) => P.p - j.toNat)
                        (fun J3 hJ3 => by sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _⟩)
                        (fun J3 (hz3, j, ()) ⟨hhz3, hjLe⟩ ih3 => ?_)
                      subst hhz3
                      sym =>
                        fsteps_nogrp
                        · fjoin_same (fun (hz' : Bool) => hz' = false)
                          · ftactic =>
                              rename_i hz' hhz'; subst hhz'
                              sym =>
                                fsteps
                                · tactic => bv_inc1 j as hj1; rw [hj1]; omega
                                · tactic => bv_inc1 j as hj1; exact ⟨rfl, by rw [hj1]; omega⟩
                          · fsteps_nogrp
                            · fjoin_same (fun (hz' : Bool) => hz' = false)
                              · fsteps; tactic => assumption
                              · fjoin0_same
                                · fsteps_nogrp
                                  · tactic => rfl
                                  · tactic =>
                                      have hjLt : j.toNat < P.p := by omega
                                      let jF : Fin P.p := ⟨j.toNat, hjLt⟩
                                      have hloDec := (hCoord jF).2.2.2.2.2.2.1
                                      rw [hlo jF] at hloDec
                                      have hloF := (decodeLoBound_some_fin hloDec).1
                                      have hge :=
                                        getElem_eq_getD pb.loWs 0#64 (i := j.toNat) (j :=
                                        j.toNat) (by omega) rfl
                                      exact False.elim
                                        (not_iv_is_finite_false (hge.symm ▸ hloF) (by assumption))
                                  · tactic => rfl
                                · fsteps_nogrp
                                  tactic =>
                                    have hjLt : j.toNat < P.p := by omega
                                    let jF : Fin P.p := ⟨j.toNat, hjLt⟩
                                    have hhiDec := (hCoord jF).2.2.2.2.2.2.2; rw [hhi jF] at hhiDec
                                    have hhiF := (decodeHiBound_some_fin hhiDec).1
                                    have hge :=
                                      getElem_eq_getD pb.hiWs 0#64 (i := j.toNat) (j :=
                                      j.toNat) (by omega) rfl
                                    exact False.elim
                                      (not_iv_is_finite_false (hge.symm ▸ hhiF) (by assumption))
                            · tactic => rfl
                        · tactic => rfl
                  · fsteps
        · sym =>
            fsteps
            tactic => exact hQp.unbox
    · fsteps; tactic => rfl

/-! ## 3. `bwen_rescale_compute_alpha_comp_wp` (Returns `1.0` Read-Only on Finite Box) -/

public theorem bwen_rescale_compute_alpha_comp_wp (Γ : Env) :
    ∀ xs m Q X, bwenRescaleComputeAlphaCompSpec xs m Q X →
      Func.wp Γ bwen_rescale_compute_alpha_body xs m Q X := by
  rintro ⟨probPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, thetaWs, out0, Rm, hm, hVal, hNg0, _hthetaL, hNonZero, hQ⟩
  unfold Func.wp bwen_rescale_compute_alpha_body
  have hQp : BoxP (Q (0x3FF0000000000000#64, ()) mem) := ⟨hQ⟩; clear hQ
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq (hVal.2.2.1.trans hNg0)
  have hpM : P.p ≤ bwenMaxDim := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC := helper_view_coord (probPtr := probPtr) (thetaOutPtr := thetaOutPtr)
    (outPtr := outPtr) hm
  clear hm
  sym =>
    fsteps_nogrp
    fjoin_same (fun (ng : BitVec 64) => ng = 1#64)
    · fsteps_nogrp
      ftactic =>
        have hngEq : ng = 1#64 := (by assumption)
        subst hngEq
        -- Loop 1 (`while (j < p)`): breaks with `pure_zero_conj = false`!
        refine wp_while_break_state (brkTs := [.bool, i64]) (lpTs := [i64])
          (fun x => x) (fun (pz, _, ()) mlB => mlB = mem ∧ pz = false)
          (fun x => x) (fun (j9, ()) => P.p - j9.toNat)
          (fun (j9, ()) ml9 => ml9 = mem ∧ j9.toNat ≤ P.p ∧
            ∀ k : Fin P.p, k.val < j9.toNat → P.rho k = 0 ∧ loVal k = 0 ∧ hiVal k = 0)
          (fun B9 (pz, j9, ()) mlB ⟨hmlB, hpzF⟩ => ?_)
          (fun B9 L9 (j9, ()) ml9 hB9 ih9 ⟨hml9, hj9Le, hAllZ⟩ => ?_)
          (fun B9 L9 hB9 hL9 => by
            sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩)
        · rcases hmlB.symm with rfl; rcases hpzF with rfl
          -- Loop 2 (`while (g < ng && pure_zero_conj)`): exits immediately since `pure_zero_conj =
          -- false`!
          refine wp_loop_inv_same (ts := [.bool, i64])
            (fun (pz10, _, ()) => pz10 = false) (fun _ => 0)
            (fun J10 hJ10 => by sym => fsteps; tactic => rfl)
            (fun J10 (pz10, g10, ()) hpz10 _ => ?_)
          subst hpz10
          peel_blocks
          sym =>
            fjoin0_same
            · ftactic =>
                -- Loop 3 (`g = 0`, `ng = 1`): finite box => `alpha = 1.0` untouched!
                refine wp_loop_inv_same (ts := [i64, i64, f64])
                  (fun (_, g11, alpha, ()) =>
                    alpha = 0x3FF0000000000000#64 ∧ (g11 = 0#64 ∨ g11 = 1#64))
                  (fun (_, g11, _, ()) => 1 - g11.toNat)
                  (fun J11 hJ11 => by sym => fsteps; tactic => exact ⟨rfl, Or.inl rfl⟩)
                  (fun J11 (j11, g11, alpha, ()) ⟨hα1, hg11⟩ ih11 => ?_)
                subst hα1
                rcases hg11 with rfl | rfl
                · sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1 = 0#64)
                        (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (g0, ()) hg0 => ?_)
                      peel_blocks; dsimp only at hg0; subst hg0
                      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.p)
                        (fun _ _ => by sym => fsteps; tactic => exact hPp) (fun _ (g1, ()) hg1 =>
                          ?_)
                      peel_blocks; dsimp only at hg1
                      refine wp_join_same_eb (ts := [i32]) (fun xs => xs.1 = 0#32)
                        (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (kd, ()) hkd => ?_)
                      peel_blocks; dsimp only at hkd; subst hkd
                      refine wp_join_same_eb (ts := [f64]) (fun xs => xs.1 = 0#64)
                        (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (gw, ()) hgw => ?_)
                      peel_blocks; dsimp only at hgw; subst hgw
                      refine wp_join_same_eb (ts := [i64, f64])
                        (fun xs => xs.2.1 = 0x3FF0000000000000#64) (fun _ _ => ?_)
                        (fun _ (_, a', ()) ha' => ?_)
                      · sym =>
                          fjoin0_same
                          · ftactic =>
                              refine wp_while_break_state (brkTs := [i64, f64]) (lpTs := [i64, f64])
                                (fun x => x) (fun (_, aB, ()) mlB12 =>
                                  mlB12 = mem ∧ aB = 0x3FF0000000000000#64)
                                (fun x => x) (fun (j12, _, ()) => P.p - j12.toNat)
                                (fun (j12, a12, ()) ml12 =>
                                  ml12 = mem ∧ j12.toNat ≤ P.p ∧ a12 = 0x3FF0000000000000#64)
                                (fun _ (_, aB, ()) _ ⟨hml, ha⟩ =>
                                  by
                                    rcases hml.symm with rfl; rcases ha with rfl
                                    sym => fsteps; tactic => rfl)
                                (fun _ _ (j12, a12, ()) _ _ ih12 ⟨hml, hj12Le, ha12⟩ => ?_)
                                (fun _ _ _ _ => by
                                  sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, rfl⟩)
                              rcases hml.symm with rfl; rcases ha12 with rfl
                              sym =>
                                fsteps_nogrp
                                · fjoin_same (fun (a' : BitVec 64) => a' = 0x3FF0000000000000#64)
                                  · ftactic =>
                                      rename_i a' ha'; subst ha'
                                      sym =>
                                        fsteps
                                        · tactic => bv_inc1 j12 as hj1; rw [hj1]; omega
                                        · tactic =>
                                            bv_inc1 j12 as hj1; exact ⟨rfl, by rw [hj1]; omega, rfl⟩
                                  · fsteps_nogrp
                                    · fjoin0_same False
                                      fsteps_nogrp
                                      · tactic => rfl
                                      · tactic =>
                                          have hjLt : j12.toNat < P.p := by omega
                                          let jF : Fin P.p := ⟨j12.toNat, hjLt⟩
                                          have hloDec := (hCoord jF).2.2.2.2.2.2.1
                                          rw [hlo jF] at hloDec
                                          have hloF := (decodeLoBound_some_fin hloDec).1
                                          have hge :=
                                            getElem_eq_getD pb.loWs 0#64 (i := j12.toNat) (j :=
                                            j12.toNat) (by omega) rfl
                                          exact False.elim
                                            (not_iv_is_finite_false (hge.symm ▸ hloF)
                                            (by assumption))
                                      · tactic =>
                                          have hjLt : j12.toNat < P.p := by omega
                                          let jF : Fin P.p := ⟨j12.toNat, hjLt⟩
                                          have hhiDec := (hCoord jF).2.2.2.2.2.2.2
                                          rw [hhi jF] at hhiDec
                                          have hhiF := (decodeHiBound_some_fin hhiDec).1
                                          have hge :=
                                            getElem_eq_getD pb.hiWs 0#64 (i := j12.toNat) (j :=
                                            j12.toNat) (by omega) rfl
                                          exact False.elim
                                            (not_iv_is_finite_false (hge.symm ▸ hhiF)
                                            (by assumption))
                                    · tactic => rfl
                                · tactic => exact ⟨rfl, rfl⟩
                          · fsteps
                      · peel_blocks; dsimp only at ha'; subst ha'
                        sym =>
                          fsteps
                          · tactic => decide
                          · tactic => exact ⟨rfl, Or.inr rfl⟩
                · have h1gt0 : fcmpLeaf .gt .d 0x3FF0000000000000#64 0#64 = true := by decide
                  sym =>
                    fsteps_nogrp
                    fjoin_same (fun (aRet : BitVec 64) => aRet = 0x3FF0000000000000#64)
                    · ftactic =>
                        rename_i aRet haRet; subst haRet
                        sym => fsteps; tactic => exact hQp.unbox
                    · fsteps_nogrp
                      fjoin_same (fun (a2 : BitVec 64) => a2 = 0x3FF0000000000000#64)
                      · fsteps; tactic => assumption
                      · fsteps; tactic => rfl
            · fsteps
        · subst hml9
          sym =>
            fsteps_nogrp
            · tactic => exact ⟨rfl, rfl⟩
            · tactic => exact ⟨rfl, rfl⟩
            · tactic => exact ⟨rfl, rfl⟩
            · fjoin0_same (0 ≤ f64ValRat (pb.loWs.getD j9.toNat 0#64))
              · fjoin0_same (f64ValRat (pb.hiWs.getD j9.toNat 0#64) ≤ 0)
                · fsteps
                  · tactic => bv_inc1 j9 as h1; rw [h1]; omega
                  · tactic =>
                      have hjLt : j9.toNat < P.p := by omega
                      let jF : Fin P.p := ⟨j9.toNat, hjLt⟩
                      have hCj := hCoord jF
                      have hgrho :=
                        getElem_eq_getD pb.rhoWs 0#64 (i := j9.toNat) (j := j9.toNat) (by omega) rfl
                      have hglo :=
                        getElem_eq_getD pb.loWs 0#64 (i := j9.toNat) (j := j9.toNat) (by omega) rfl
                      have hghi :=
                        getElem_eq_getD pb.hiWs 0#64 (i := j9.toNat) (j := j9.toNat) (by omega) rfl
                      have hloDec := hCj.2.2.2.2.2.2.1; rw [hlo jF] at hloDec
                      have hhiDec := hCj.2.2.2.2.2.2.2; rw [hhi jF] at hhiDec
                      obtain ⟨hloF, hloV⟩ := decodeLoBound_some_fin hloDec
                      obtain ⟨hhiF, hhiV⟩ := decodeHiBound_some_fin hhiDec
                      have hrho0 : P.rho jF = 0 := by
                        by_cases h0 : P.rho jF = 0; · exact h0
                        · exfalso
                          have hpos : 0 < f64ValRat (pb.rhoWs[j9.toNat]'(by omega)) := by
                            rw [hgrho, hCj.2.2.2.2.2.1]; have := P.hrho jF; grind
                          have h1 := (fcmpLeaf_gt_zero_iff (hgrho.symm ▸ hCj.2.2.2.2.1)).mpr hpos
                          have hcf : fcmpLeaf .gt .d (pb.rhoWs[j9.toNat]'(by omega)) 0#64 = false :=
                            (by assumption)
                          rw [h1] at hcf; cases hcf
                      have hlo0 : loVal jF = 0 := by
                        have hloGe0 : 0 ≤ f64ValRat (pb.loWs.getD j9.toNat 0#64) := (by assumption)
                        by_cases hgt : 0 < loVal jF
                        · exfalso
                          have h1 :=
                            (fcmpLeaf_gt_zero_iff (hglo.symm ▸ hloF)).mpr
                              (by rw [hglo, hloV]; exact hgt)
                          have hcf : fcmpLeaf .gt .d (pb.loWs[j9.toNat]'(by omega)) 0#64 = false :=
                            (by assumption)
                          rw [h1] at hcf; cases hcf
                        · grind
                      have hhi0 : hiVal jF = 0 := by
                        have hhiLe0 : f64ValRat (pb.hiWs.getD j9.toNat 0#64) ≤ 0 := (by assumption)
                        by_cases hlt : hiVal jF < 0
                        · exfalso
                          have h1 :=
                            (fcmpLeaf_lt_zero_iff (hghi.symm ▸ hhiF)).mpr
                              (by rw [hghi, hhiV]; exact hlt)
                          have hcf : fcmpLeaf .lt .d (pb.hiWs[j9.toNat]'(by omega)) 0#64 = false :=
                            (by assumption)
                          rw [h1] at hcf; cases hcf
                        · grind
                      bv_inc1 j9 as hj1
                      refine ⟨rfl, by rw [hj1]; omega, fun k hk => ?_⟩
                      rw [hj1] at hk
                      by_cases hkj : k.val = j9.toNat
                      · have hke : k = jF := Fin.ext hkj; rw [hke]; exact ⟨hrho0, hlo0, hhi0⟩
                      · exact hAllZ k (by omega)
                · fsteps
                  · tactic => exact ⟨rfl, rfl⟩
                  · tactic =>
                      have hjLt : j9.toNat < P.p := by omega
                      let jF : Fin P.p := ⟨j9.toNat, hjLt⟩
                      have hhiDec := (hCoord jF).2.2.2.2.2.2.2; rw [hhi jF] at hhiDec
                      obtain ⟨hhiF, _⟩ := decodeHiBound_some_fin hhiDec
                      have hghi :=
                        getElem_eq_getD pb.hiWs 0#64 (i := j9.toNat) (j := j9.toNat) (by omega) rfl
                      by_cases hgt : 0 < f64ValRat (pb.hiWs.getD j9.toNat 0#64)
                      · exfalso
                        have h1 :=
                          (fcmpLeaf_gt_zero_iff (hghi.symm ▸ hhiF)).mpr (by rw [hghi]; exact hgt)
                        have hcf : fcmpLeaf .gt .d (pb.hiWs[j9.toNat]'(by omega)) 0#64 = false :=
                          (by assumption)
                        rw [h1] at hcf; cases hcf
                      · grind
                  · tactic =>
                      have hjLt : j9.toNat < P.p := by omega
                      let jF : Fin P.p := ⟨j9.toNat, hjLt⟩
                      have hhiDec := (hCoord jF).2.2.2.2.2.2.2; rw [hhi jF] at hhiDec
                      have hhiF := (decodeHiBound_some_fin hhiDec).1
                      have hghi :=
                        getElem_eq_getD pb.hiWs 0#64 (i := j9.toNat) (j := j9.toNat) (by omega) rfl
                      exact False.elim (not_iv_is_finite_false (hghi.symm ▸ hhiF) (by assumption))
              · fsteps
                · tactic => exact ⟨rfl, rfl⟩
                · tactic =>
                    have hjLt : j9.toNat < P.p := by omega
                    let jF : Fin P.p := ⟨j9.toNat, hjLt⟩
                    have hloDec := (hCoord jF).2.2.2.2.2.2.1; rw [hlo jF] at hloDec
                    obtain ⟨hloF, _⟩ := decodeLoBound_some_fin hloDec
                    have hglo :=
                      getElem_eq_getD pb.loWs 0#64 (i := j9.toNat) (j := j9.toNat) (by omega) rfl
                    by_cases hlt : f64ValRat (pb.loWs.getD j9.toNat 0#64) < 0
                    · exfalso
                      have h1 :=
                        (fcmpLeaf_lt_zero_iff (hglo.symm ▸ hloF)).mpr (by rw [hglo]; exact hlt)
                      have hcf : fcmpLeaf .lt .d (pb.loWs[j9.toNat]'(by omega)) 0#64 = false :=
                        (by assumption)
                      rw [h1] at hcf; cases hcf
                    · grind
                · tactic =>
                    have hjLt : j9.toNat < P.p := by omega
                    let jF : Fin P.p := ⟨j9.toNat, hjLt⟩
                    have hloDec := (hCoord jF).2.2.2.2.2.2.1; rw [hlo jF] at hloDec
                    have hloF := (decodeLoBound_some_fin hloDec).1
                    have hglo :=
                      getElem_eq_getD pb.loWs 0#64 (i := j9.toNat) (j := j9.toNat) (by omega) rfl
                    exact False.elim (not_iv_is_finite_false (hglo.symm ▸ hloF) (by assumption))
            · tactic =>
                exfalso
                have hjEq : j9.toNat = P.p := by omega
                rcases hNonZero with ⟨c, hc⟩
                have ⟨h1, h2, h3⟩ := hAllZ c (by omega)
                rcases hc with h | h | h <;> grind
    · fsteps; tactic => rfl

/-! ## 4. `bwen_rescale_dual_for_beta_comp_wp` (Returns `true` on Retry 0 with `θ = r`) -/

private theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem ldF64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + i * 8#64) = some xs[i.toNat] := by
  rw [show a + i * 8#64 = a + BitVec.ofNat 64 (8 * i.toNat) from addr_mul8 a i i.toNat rfl]
  rw [array64_focus a xs hi, sep_assoc] at h; exact loadVal_cell (t := f64) (by decide) h

private theorem ldF64_idx {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] := by
  rw [array64_focus a xs hi, sep_assoc] at h; exact loadVal_cell (t := f64) (by decide) h

private theorem wp_st_f64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (a : BitVec 64)
    (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} {v : Arg Val f64} {R : Mem 64 → Prop}
    {m : Mem 64} {cont : Expr Val Cont rs} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off < xs.length)
    (hk : ∀ m', (array64 a (xs.set off v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v (Arg.var p) cont) m := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v.val (by decide) h
  exact ⟨hp ▸ h1, hk _ (by dsimp only [Arg.val]; rw [hp, array64_set a xs hi, sep_assoc]; exact h2)⟩

private theorem wp_st_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (a : BitVec 64)
    (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} {v : Arg Val i64} {R : Mem 64 → Prop}
    {m : Mem 64} {cont : Expr Val Cont rs} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off < xs.length)
    (hk : ∀ m', (array64 a (xs.set off v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v (Arg.var p) cont) m := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := i64) v.val (by decide) h
  exact ⟨hp ▸ h1, hk _ (by dsimp only [Arg.val]; rw [hp, array64_set a xs hi, sep_assoc]; exact h2)⟩

public theorem bwen_rescale_dual_for_beta_comp_wp (Γ : Env)
    (hDual : Γ.Has "bwen_dual_lower" bwenDualLowerCompSpec)
    (hKacz : Γ.Has "bwen_rescale_kaczmarz_project" bwenRescaleKaczmarzCompSpec)
    (hAlpha : Γ.Has "bwen_rescale_compute_alpha" bwenRescaleComputeAlphaCompSpec) :
    ∀ xs m Q X, bwenRescaleDualForBetaCompSpec xs m Q X →
      Func.wp Γ bwen_rescale_dual_for_beta_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, rPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, betaWs, rWs, thetaWs, out0, Rm,
      hm, hVal, hNg0, hRhoSep, hNonZero, hbetaL, hrL, hthetaL, hrBd, hQ⟩
  unfold Func.wp bwen_rescale_dual_for_beta_body
  have hQp : BoxP (∀ (thetaWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      thetaWs'.length = P.n →
      (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs' ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
      (∀ i : Fin P.n,
        f64IsFinite (thetaWs'.getD i.val 0#64) = true ∧
        f64ValRat (thetaWs'.getD i.val 0#64) = f64ValRat (rWs.getD i.val 0#64)) →
      Q (true, ()) m') := ⟨hQ⟩
  clear hQ
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hMrH950 : Reg.M_rHat ≤ pow2Z 950 :=
    Rat.le_trans (regime_M_rHat_le_422' Reg) (pow2Z_le_of_le (by omega))
  have hm0 : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out0 Rm
    mem := hm
  obtain ⟨_, hHdr0⟩ := probMem_view_hdr
    (F := (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm)
    (by unfold RescaleMem at hm0; exact sep_cast hm0 (by ac_rfl))
  clear hm
  have hLdN : loadVal mem i64 probPtr = some ps.n := by
    simpa [BitVec.add_zero] using
      loadVal_array64 (i := 0) (by dsimp only [List.length]; decide) hHdr0
  fsteps_straight; refine wp_ld hLdN ?_; fsteps_straight
  -- Loop 1: copy `r` -> `theta_out`
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => i.toNat ≤ P.n ∧
      ∃ thL, thL.length = P.n ∧
        RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thL out0 Rm ml ∧
        ∀ k : Fin P.n, k.val < i.toNat → thL.getD k.val 0#64 = rWs.getD k.val 0#64)
    (fun (i, ()) _ => P.n - i.toNat)
    (fun J1 hJ1 => by
      fsteps_straight; apply hJ1
      exact ⟨Nat.zero_le _, thetaWs, hthetaL, hm0, fun _ h => by simp at h⟩)
    (fun J1 (i, ()) ml hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hiLe, thL, hthL, hmL, hEq1⟩
  have hRT := rescale_view_r_theta hmL
  rw [sep_assoc] at hRT
  clear hm0 hHdr0 hLdN
  fsteps_straight; fguard => hiLt0 hiGe0
  · have hiLt : i.toNat < P.n := by omega
    fsteps_straight
    refine wp_ld (ldF64_mul8 (a := rPtr) (i := i) (by omega) hRT) ?_; fsteps_straight
    fguard => _ hnotFin
    rotate_left 1
    · have hgr := getElem_eq_getD rWs 0#64 (i := i.toNat) (j := i.toNat) (by omega) rfl
      exact False.elim (not_iv_is_finite_false (hgr.symm ▸ (hrBd ⟨i.toNat, hiLt⟩).1) hnotFin)
    fsteps_straight
    refine wp_ld (ldF64_mul8 (a := rPtr) (i := i) (by omega) hRT) ?_; fsteps_straight
    have hThF := rescale_view_theta hmL
    refine wp_st_f64 thetaOutPtr i.toNat (addr_mul8 thetaOutPtr i i.toNat rfl) hThF (by omega)
      fun m' hm' => ?_
    dsimp only [Arg.val] at hm'; fsteps_straight
    have h1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
    refine ih1 (i + 1#64, ()) m' (by dsimp only; rw [h1]; omega)
      ⟨by rw [h1]; omega, thL.set i.toNat rWs[i.toNat], by simp [hthL],
        rescale_of_theta hm', fun k hk => ?_⟩
    rw [h1] at hk
    by_cases hki : k.val = i.toNat
    · rw [hki, getD_set_self thL i.toNat _ 0#64 (by omega),
        getElem_eq_getD rWs 0#64 (by omega) rfl]
    · rw [getD_set_ne thL i.toNat k.val _ 0#64 (by omega)]; exact hEq1 k (by omega)
  · have hAll1 : ∀ k : Fin P.n, thL.getD k.val 0#64 = rWs.getD k.val 0#64 :=
      fun k => hEq1 k (by omega)
    clear hRT J1 ih1 hiLe hEq1
    fsteps_straight
    let Rext : Mem 64 → Prop :=
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ array64 rPtr rWs ⋆ Rm
    refine head_wp_call (vs := (probPtr, thetaOutPtr, outPtr, ())) rfl
      (hKacz (probPtr, thetaOutPtr, outPtr, ()) ml _ X
        ⟨ps, pb, P, loVal, hiVal, hlo, hhi, thL, out0, Rext,
          by unfold RescaleMem at hmL; dsimp only [Rext]; exact sep_cast hmL (by ac_rfl),
          hVal, hNg0, hthL, ?_⟩)
    dsimp only; fsteps_straight
    refine head_wp_call (vs := (probPtr, thetaOutPtr, outPtr, ())) rfl
      (hAlpha (probPtr, thetaOutPtr, outPtr, ()) ml _ X
        ⟨ps, pb, P, loVal, hiVal, hlo, hhi, thL, out0, Rext,
          by unfold RescaleMem at hmL; dsimp only [Rext]; exact sep_cast hmL (by ac_rfl),
          hVal, hNg0, hthL, hNonZero, ?_⟩)
    dsimp only; fsteps_straight
    -- Loop 2: scale `theta_out[i] = 1.0 * theta_out[i]`
    refine wp_loop_inv (ts := [i64])
      (fun (i14, ()) ml14 => i14.toNat ≤ P.n ∧
        ∃ th14, th14.length = P.n ∧
          RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs th14 out0 Rm ml14 ∧
          ∀ k : Fin P.n,
            f64IsFinite (th14.getD k.val 0#64) = true ∧
            f64ValRat (th14.getD k.val 0#64) = f64ValRat (rWs.getD k.val 0#64))
      (fun (i14, ()) _ => P.n - i14.toNat)
      (fun J14 hJ14 => by
        fsteps_straight; apply hJ14
        exact ⟨Nat.zero_le _, thL, hthL, hmL, fun k => by rw [hAll1 k]; exact ⟨(hrBd k).1, rfl⟩⟩)
      (fun J14 (i14, ()) ml14 hinv14 ih14 => ?_)
    rcases hinv14 with ⟨hi14Le, th14, hth14, hm14, hPres14⟩
    have hTh14 := rescale_view_theta hm14
    fsteps_straight; fguard => hi14Lt0 hi14Ge0
    · have hiLt : i14.toNat < P.n := by omega
      fsteps_straight
      refine wp_ld (ldF64_mul8 (a := thetaOutPtr) (i := i14) (by omega) hTh14) ?_
      fsteps_straight; rename_i r hRel
      refine wp_st_f64 thetaOutPtr i14.toNat (addr_mul8 thetaOutPtr i14 i14.toNat rfl)
        hTh14 (by omega) fun m14' hm14' => ?_
      dsimp only [Arg.val] at hm14'; fsteps_straight
      have h1 : (i14 + 1#64).toNat = i14.toNat + 1 := bv64_add1_toNat i14 (by omega)
      have hgt := getElem_eq_getD th14 0#64 (i := i14.toNat) (j := i14.toNat) (by omega) rfl
      have ⟨hcurF, hcurV⟩ := hPres14 ⟨i14.toNat, hiLt⟩
      have ⟨hyF, hyV⟩ := fmul_one_exact (hgt.symm ▸ hcurF)
        (by rw [hgt, hcurV]; exact Rat.le_trans (hrBd ⟨i14.toNat, hiLt⟩).2 hMrH950) hRel
      refine ih14 (i14 + 1#64, ()) m14' (by dsimp only; rw [h1]; omega)
        ⟨by rw [h1]; omega, th14.set i14.toNat r, by simp [hth14],
          rescale_of_theta (sep_cast hm14' (by ac_rfl)), fun k => ?_⟩
      by_cases hki : k.val = i14.toNat
      · rw [hki, GrindCheckers.Common.getD_set_self th14 i14.toNat r 0#64 (by omega), hyV, hgt,
          hcurV]
        exact ⟨hyF, rfl⟩
      · rw [GrindCheckers.Common.getD_set_ne th14 i14.toNat k.val r 0#64 (by omega)]
        exact hPres14 k
    · -- Retry loop (`retry = 0u`): first `bwen_dual_lower` call returns `true` unconditionally!
      clear hTh14 J14 ih14 hi14Le
      fsteps_straight
      refine wp_while_break_state (brkTs := [i64, i32]) (lpTs := [i64, i32])
        (fun x => x) (fun _ _ => False)
        (fun x => x) (fun (_, r15, ()) => 10 - r15.toNat)
        (fun (_, r15, ()) ml15 => r15 = 0#32 ∧ ml15 = ml14)
        (fun _ _ _ hFalse => False.elim hFalse)
        (fun _ _ (i15, r15, ()) ml15 _ _ ⟨hr15, hml15⟩ => ?_)
        (fun _ _ _ hL => by fsteps_straight; apply hL; exact ⟨rfl, rfl⟩)
      subst hr15 hml15
      fsteps_straight; fguard; fsteps_straight
      refine head_wp_call (vs := (probPtr, betaPtr, thetaOutPtr, outPtr, ())) rfl
        (hDual (probPtr, betaPtr, thetaOutPtr, outPtr, ()) ml15 _ X
          ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, betaWs, th14, out0,
            array64 rPtr rWs ⋆ Rm,
            by unfold RescaleMem at hm14; exact sep_cast hm14 (by ac_rfl),
            hVal, hNg0, hRhoSep, hbetaL, hth14,
            fun i => ⟨(hPres14 i).1, by rw [(hPres14 i).2]; exact (hrBd i).2⟩,
            fun out' m' _ _ _ _ _ hm' _ _ _ _ => ?_⟩)
      dsimp only; fguard; fsteps_straight
      exact hQp.unbox th14 out' m' hth14 (sep_cast hm' (by ac_rfl)) hPres14

/-! ## 5. `bwen_check_cert_validated_comp_wp` (Guaranteed `return true`, `certified = 1`) -/

public theorem bwen_check_cert_validated_comp_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperCompSpec)
    (hDual : Γ.Has "bwen_dual_lower" bwenDualLowerCompSpec) :
    ∀ xs m Q X, bwenCheckCertValidatedCompSpec xs m Q X →
      Func.wp Γ bwen_check_cert_validated_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, thetaPtr, tol, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, βstar, betaWs, thetaWs, w2nWs, out0, Rm,
      hm, hVal, hNg0, hRhoSep, hbNe, htNe, hwNe, htolF, htolNN,
      hbetaL, hthetaL, hw2nL, hBetaFin, hThetaFin, hBox, hStar, hMin, hResErr, hTarget, hQ⟩
  unfold Func.wp bwen_check_cert_validated_body
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hQp : BoxP (∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      w2nWs'.length = 2 * P.n →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
      out'.certified = 1#64 → out'.errCode = bwenErrOk →
      (f64IsFinite out'.rad_hi = true →
        0 ≤ f64ValRat out'.rad_hi ∧
        2 * f64ValRat out'.gap_hi ≤ ratSq (f64ValRat out'.rad_hi)) →
      (∃ C : Fin P.effNg → Rat,
        f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
        ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) →
      UnifiedCertWitness P betaWs tol out'.D_lo out'.P_hi out'.gap_hi →
      Q (true, ()) m') := ⟨hQ⟩
  clear hQ
  have hmOut0 : (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 work2nPtr w2nWs ⋆ Rm)) mem :=
    sep_cast hm (by dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords]; ac_rfl)
  clear hm
  have htolGe0 : fcmpLeaf .ge .d tol 0#64 = true := (fcmpLeaf_ge_zero_iff htolF).mpr htolNN
  fsteps_straight
  refine wp_st_f64 outPtr 0 (BitVec.add_zero outPtr).symm hmOut0
    (by dsimp only [List.length]; decide) fun m1 hm1 => ?_
  dsimp only [List.set, Arg.val] at hm1; fsteps_straight
  refine wp_st_f64 outPtr 1 rfl hm1 (by dsimp only [List.length]; decide) fun m2 hm2 => ?_
  dsimp only [List.set, Arg.val] at hm2; fsteps_straight
  refine wp_st_f64 outPtr 2 rfl hm2 (by dsimp only [List.length]; decide) fun m3 hm3 => ?_
  dsimp only [List.set, Arg.val] at hm3; fsteps_straight
  refine wp_st_f64 outPtr 3 rfl hm3 (by dsimp only [List.length]; decide) fun m4 hm4 => ?_
  dsimp only [List.set, Arg.val] at hm4; fsteps_straight
  refine wp_st_i64 outPtr 6 rfl hm4 (by dsimp only [List.length]; decide) fun m5 hm5 => ?_
  dsimp only [List.set, Arg.val] at hm5; fsteps_straight
  refine wp_st_i64 outPtr 8 rfl hm5 (by dsimp only [List.length]; decide) fun m6 hm6 => ?_
  dsimp only [List.set, Arg.val] at hm6; fsteps_straight
  fguard => _ htolNF
  rotate_left 1; · exact False.elim (not_iv_is_finite_false htolF htolNF)
  fguard => _ htolLt
  rotate_left 1; · rw [htolGe0] at htolLt; cases htolLt
  fguard; fguard; fguard; fsteps_straight
  let outInit : BwenCertOutStruct :=
    ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits, out0.tmp_lo, out0.tmp_hi,
      0#64, out0.screenedCount, bwenErrOk⟩
  refine head_wp_call (vs := (probPtr, betaPtr, work2nPtr, outPtr, ())) rfl
    (hPrimal (probPtr, betaPtr, work2nPtr, outPtr, ()) m6 _ X
      ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, betaWs, w2nWs, outInit,
        array64 thetaPtr thetaWs ⋆ Rm,
        sep_cast hm6 (by
          dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, outInit, ivNInfBits,
            ivPInfBits, bwenErrOk]; ac_rfl),
        hVal, hNg0, hbetaL, hw2nL, hBetaFin, hBox,
        fun w2nWs1 out1 m1' hw2n1 hm1' hPhiF hBoxU hsβEx hPhiLo hPhiUb => ?_⟩)
  dsimp only; fguard; fsteps_straight
  have hmDual : (ProbMem probPtr ps pb ⋆
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out1 ⋆
      (array64 work2nPtr w2nWs1 ⋆ Rm)) m1' := by
    simp only [hbNe, ↓reduceIte]; exact sep_cast hm1' (by ac_rfl)
  refine head_wp_call (vs := (probPtr, betaPtr, thetaPtr, outPtr, ())) rfl
    (hDual (probPtr, betaPtr, thetaPtr, outPtr, ()) m1' _ X
      ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, betaWs, thetaWs, out1,
        array64 work2nPtr w2nWs1 ⋆ Rm, hmDual, hVal, hNg0, hRhoSep,
        fun _ => hbetaL, hthetaL,
        fun i => ⟨hThetaFin i, regime_theta_abs_le_M_rHat Reg hBox hResErr i⟩,
        fun out2 m2' hp2 hg2 hr2 hc2 hs2 hm2' hDloF hCex hDloLo hDloHi => ?_⟩)
  simp only [hbNe, ↓reduceIte] at hm2'
  have hmOut2 : (array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi, out2.tmp_lo,
      out2.tmp_hi, out2.certified, out2.screenedCount, out2.errCode] ⋆
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 work2nPtr w2nWs1 ⋆ Rm)) m2' :=
    sep_cast hm2' (by dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords]; ac_rfl)
  have hSub950 := checkCert_sub_950 Reg hBox hResErr (hp2 ▸ hPhiLo) (hp2 ▸ hPhiUb) hDloLo hDloHi
  clear hm2' hm1' hm6 hm5 hm4 hm3 hm2 hm1 hmOut0
  dsimp only; fguard; fsteps_straight
  refine wp_ld (ldF64_idx (i := 1) (by dsimp only [List.length]; decide) hmOut2) ?_; fsteps_straight
  refine wp_ld (show loadVal m2' f64 outPtr = some out2.D_lo from by
    simpa [BitVec.add_zero] using
      ldF64_idx (i := 0) (by dsimp only [List.length]; decide) hmOut2) ?_; fsteps_straight
  refine head_wp_call (vs := (out2.P_hi, out2.D_lo, ())) rfl
    (hSubHi (out2.P_hi, out2.D_lo, ()) m2' _ X
      ⟨hp2 ▸ hPhiF, hDloF, hSub950, fun gapHi hgapF hgapGe hgapLe => ?_⟩)
  have ⟨hgapNN, hgapLeTol⟩ : 0 ≤ f64ValRat gapHi ∧ f64ValRat gapHi ≤ f64ValRat tol := by
    rcases hTarget with ⟨hρPos, hPrim⟩ | ⟨hTolBase, hPrim⟩
    · exact Reg.dual_gap_cert_of_primal_err_rho hρPos hStar hMin hBox hPrim hResErr
        (hp2 ▸ hPhiLo) (hp2 ▸ hPhiUb) hDloHi hDloLo hgapGe hgapLe
    · exact Reg.dual_gap_cert_of_primal_err_box hTolBase hStar hMin hBox hPrim hResErr
        (hp2 ▸ hPhiLo) (hp2 ▸ hPhiUb) hDloHi hDloLo hgapGe hgapLe
  have hgapGe0 : fcmpLeaf .ge .d gapHi 0#64 = true := (fcmpLeaf_ge_zero_iff hgapF).mpr hgapNN
  have hgapLeT : fcmpLeaf .le .d gapHi tol = true := (fcmpLeaf_eq_rat_le hgapF htolF).mpr hgapLeTol
  dsimp only
  fguard => _ hgapNF
  rotate_left 1; · exact False.elim (not_iv_is_finite_false hgapF hgapNF)
  fguard => _ hgapLt
  rotate_left 1; · rw [hgapGe0] at hgapLt; cases hgapLt
  fsteps_straight
  refine wp_st_f64 outPtr 2 rfl hmOut2 (by dsimp only [List.length]; decide) fun m3' hm3' => ?_
  dsimp only [List.set, Arg.val] at hm3'; fsteps_straight
  refine head_wp_call (vs := (0x4000000000000000#64, gapHi, ())) rfl
    (hMulHi (0x4000000000000000#64, gapHi, ()) m3' _ X fun twoGap htwoGap => ?_)
  dsimp only; fsteps_straight
  refine head_wp_call (vs := (twoGap, ())) rfl
    (hSqrtHi (twoGap, ()) m3' _ X fun radHi hradHi => ?_)
  dsimp only; fsteps_straight
  refine wp_st_f64 outPtr 3 rfl hm3' (by dsimp only [List.length]; decide) fun m4' hm4' => ?_
  dsimp only [List.set, Arg.val] at hm4'
  fguard => _ hgapGt
  rotate_left 1; · rw [hgapLeT] at hgapGt; cases hgapGt
  fsteps_straight
  refine wp_st_i64 outPtr 6 rfl hm4' (by dsimp only [List.length]; decide) fun m5' hm5' => ?_
  dsimp only [List.set, Arg.val] at hm5'; fsteps_straight
  refine wp_st_i64 outPtr 8 rfl hm5' (by dsimp only [List.length]; decide) fun m6' hm6' => ?_
  dsimp only [List.set, Arg.val] at hm6'; fsteps_straight
  have hRad : f64IsFinite radHi = true →
      0 ≤ f64ValRat radHi ∧ 2 * f64ValRat gapHi ≤ ratSq (f64ValRat radHi) := by
    intro hradF
    obtain ⟨htgF, _, hradNN, hsqLe⟩ := hradHi hradF
    obtain ⟨_, _, hmulLe⟩ := htwoGap htgF
    rw [f64ValRat_two] at hmulLe
    exact ⟨hradNN, Rat.le_trans hmulLe hsqLe⟩
  rcases hsβEx with ⟨sβ, hNorm, hUniObj⟩
  rcases hCex with ⟨C, hDloC, hCb⟩
  refine hQp.unbox w2nWs1
    ⟨out2.D_lo, out2.P_hi, gapHi, radHi, out2.tmp_lo, out2.tmp_hi,
      1#64, out2.screenedCount, bwenErrOk⟩
    m6' hw2n1
    (sep_cast hm6' (by dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, bwenErrOk]; ac_rfl))
    rfl rfl hRad ⟨C, hDloC, hCb⟩
    ⟨hbetaL, htolF, htolNN, hDloF, hp2 ▸ hPhiF, hgapF, hgapNN, hgapLeTol, hgapGe, hBetaFin,
      sβ, θ, C, hBoxU, hNorm, hp2 ▸ hUniObj, hDloC, hCb⟩

/-! ## 6. Combined Checker Segment Certificates (`dualGapCheckerCoreCert`,
  `dualGapCheckerEntryCert`) -/

public theorem dualGapCheckerCoreCert :
    SegCert dualGapIv64Specs checkerCoreFns dualGapCheckerCoreSpecs := by
  intro Γ hIv hSat
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hIv in dualGapIv64Specs
  has_spec hAddHiC : "f64_add_hi",
    (specOr f64AddHiSpec f64AddHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hSubLoC : "f64_sub_lo",
    (specOr f64SubLoSpec f64SubLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hSubHiC : "f64_sub_hi",
    (specOr f64SubHiSpec f64SubHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hMulLoC : "f64_mul_lo",
    (specOr f64MulLoSpec f64MulLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hMulHiC : "f64_mul_hi",
    (specOr f64MulHiSpec f64MulHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hDivLoC : "f64_div_lo",
    (specOr f64DivLoSpec f64DivLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hDivHiC : "f64_div_hi",
    (specOr f64DivHiSpec f64DivHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hSqrtHiC : "f64_sqrt_hi",
    (specOr f64SqrtHiSpec f64SqrtHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hDotC : "iv_dot_f64", (specOr ivDotF64Spec ivDotF64CompSpec) from hIv in dualGapIv64Specs
  has_spec hNormC : "iv_norm2_sq_f64", (specOr ivNorm2SqF64Spec ivNorm2SqF64CompSpec)
    from hIv in dualGapIv64Specs
  has_spec hDotNormC : "iv_dot_and_norm_f64",
    (specOr ivDotAndNormF64Spec ivDotAndNormF64CompSpec) from hIv in dualGapIv64Specs
  has_spec hEncPairC : "iv_norm_enclose_pair",
    (specOr ivNormEnclosePairSpec ivNormEnclosePairCompSpec)
    from hIv in dualGapIv64Specs
  has_spec hHalfC : "bwen_half_conj_hi", (specOr bwenHalfConjHiSpec bwenHalfConjHiCompSpec)
    from hSat in dualGapCheckerCoreSpecs
  has_spec hCoordC : "bwen_coord_conj_hi_p", (specOr bwenCoordConjHiPSpec bwenCoordConjHiPCompSpec)
    from hSat in dualGapCheckerCoreSpecs
  has_spec hPure : "bwen_group_is_pure", bwenGroupIsPureSpec from hSat in dualGapCheckerCoreSpecs
  has_spec hGrpConjC : "bwen_group_conj_hi", (specOr bwenGroupConjHiSpec bwenGroupConjHiCompSpec)
    from hSat in dualGapCheckerCoreSpecs
  have hAddHi := has_of_specOr_left hAddHiC; have hAddHiComp := has_of_specOr_right hAddHiC
  have hSubLo := has_of_specOr_left hSubLoC; have hSubLoComp := has_of_specOr_right hSubLoC
  have hSubHi := has_of_specOr_left hSubHiC; have hSubHiComp := has_of_specOr_right hSubHiC
  have hMulLo := has_of_specOr_left hMulLoC; have hMulLoComp := has_of_specOr_right hMulLoC
  have hMulHi := has_of_specOr_left hMulHiC; have hMulHiComp := has_of_specOr_right hMulHiC
  have hDivLo := has_of_specOr_left hDivLoC
  have hDivHi := has_of_specOr_left hDivHiC; have hDivHiComp := has_of_specOr_right hDivHiC
  have hSqrtHi := has_of_specOr_left hSqrtHiC; have hSqrtHiComp := has_of_specOr_right hSqrtHiC
  have hDot := has_of_specOr_left hDotC; have hDotComp := has_of_specOr_right hDotC
  have hNorm := has_of_specOr_left hNormC; have hNormComp := has_of_specOr_right hNormC
  have hDotNorm := has_of_specOr_left hDotNormC; have hDotNormComp := has_of_specOr_right hDotNormC
  have hEncPair := has_of_specOr_left hEncPairC; have hEncPairComp := has_of_specOr_right hEncPairC
  have hHalf := has_of_specOr_left hHalfC; have hHalfComp := has_of_specOr_right hHalfC
  have hCoord := has_of_specOr_left hCoordC; have hCoordComp := has_of_specOr_right hCoordC
  have hGrpConj := has_of_specOr_left hGrpConjC; have hGrpConjComp := has_of_specOr_right hGrpConjC
  exact ⟨SpecEntry.Impl.of (bwen_prob_bytes_size_wp Γ),
    SpecEntry.Impl.of (bwen_validate_prob_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr (bwen_half_conj_hi_wp Γ hSubHi hMulLo hMulHi hDivHi)
      (bwen_half_conj_hi_comp_wp Γ hSubHiComp hMulLoComp hMulHiComp hDivHiComp)),
    SpecEntry.Impl.of (impl_of_specOr (bwen_coord_conj_hi_p_wp Γ hSubHi hHalf)
      (bwen_coord_conj_hi_p_comp_wp Γ hSubHiComp hHalfComp)),
    SpecEntry.Impl.of (bwen_group_is_pure_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_primal_upper_wp Γ hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm)
      (bwen_primal_upper_comp_wp Γ hAddHiComp hSubLoComp hMulHiComp hDivHiComp
        hSqrtHiComp hDotNormComp)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_group_conj_hi_wp Γ hDn hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hDivHi hSqrtHi
        hDot hDotNorm hEncPair hCoord hPure)
      (bwen_group_conj_hi_comp_wp Γ hAddHiComp hSubLoComp hMulHiComp hDivHiComp
        hDotComp hDotNorm hEncPairComp hCoordComp)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_dual_lower_wp Γ hAddHi hSubLo hMulHi hSqrtHi hDot hNorm hGrpConj)
      (bwen_dual_lower_comp_wp Γ hAddHiComp hSubLoComp hMulHiComp hSqrtHiComp
        hDotComp hNormComp hGrpConjComp)),
    trivial⟩

public theorem dualGapCheckerEntryCert :
    SegCert (dualGapIv64Specs ++ dualGapCheckerCoreSpecs) checkerEntryFns
      dualGapCheckerEntrySpecs := by
  intro Γ hDeps hSat
  have hIv := hDeps.left; have hCore := hDeps.right
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hIv in dualGapIv64Specs
  has_spec hAddLoC : "f64_add_lo",
    (specOr f64AddLoSpec f64AddLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hAddHiC : "f64_add_hi",
    (specOr f64AddHiSpec f64AddHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hSubLoC : "f64_sub_lo",
    (specOr f64SubLoSpec f64SubLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hSubHiC : "f64_sub_hi",
    (specOr f64SubHiSpec f64SubHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hMulLoC : "f64_mul_lo",
    (specOr f64MulLoSpec f64MulLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hMulHiC : "f64_mul_hi",
    (specOr f64MulHiSpec f64MulHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hDivLoC : "f64_div_lo",
    (specOr f64DivLoSpec f64DivLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hSqrtHiC : "f64_sqrt_hi",
    (specOr f64SqrtHiSpec f64SqrtHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hDotC : "iv_dot_f64", (specOr ivDotF64Spec ivDotF64CompSpec) from hIv in dualGapIv64Specs
  has_spec hSz : "bwen_prob_bytes_size", bwenProbBytesSizeSpec from hCore in dualGapCheckerCoreSpecs
  has_spec hValidate : "bwen_validate_prob",
    bwenValidateProbSpec from hCore in dualGapCheckerCoreSpecs
  has_spec hPure : "bwen_group_is_pure", bwenGroupIsPureSpec from hCore in dualGapCheckerCoreSpecs
  has_spec hPrimalC : "bwen_primal_upper", (specOr bwenPrimalUpperSpec bwenPrimalUpperCompSpec)
    from hCore in dualGapCheckerCoreSpecs
  has_spec hDualC : "bwen_dual_lower", (specOr bwenDualLowerSpec bwenDualLowerCompSpec)
    from hCore in dualGapCheckerCoreSpecs
  has_spec hSglTerm : "bwen_sgl_term_sq", bwenSglTermSqSpec from hSat in dualGapCheckerEntrySpecs
  has_spec hBisect : "bwen_sgl_bisect_alpha",
    bwenSglBisectAlphaSpec from hSat in dualGapCheckerEntrySpecs
  has_spec hKaczC : "bwen_rescale_kaczmarz_project",
    (specOr bwenRescaleKaczmarzProjectSpec bwenRescaleKaczmarzCompSpec)
    from hSat in dualGapCheckerEntrySpecs
  has_spec hAlphaC : "bwen_rescale_compute_alpha",
    (specOr bwenRescaleComputeAlphaSpec bwenRescaleComputeAlphaCompSpec)
    from hSat in dualGapCheckerEntrySpecs
  has_spec hRescaleC : "bwen_rescale_dual_for_beta",
    (specOr bwenRescaleDualForBetaSpec bwenRescaleDualForBetaCompSpec)
    from hSat in dualGapCheckerEntrySpecs
  has_spec hCheckValC : "bwen_check_cert_validated",
    (specOr bwenCheckCertValidatedSpec bwenCheckCertValidatedCompSpec)
    from hSat in dualGapCheckerEntrySpecs
  has_spec hCheckCert : "bwen_check_cert", bwenCheckCertSpec from hSat in dualGapCheckerEntrySpecs
  has_spec hParse : "bwen_parse_prob_bytes",
    bwenParseProbBytesSpec from hSat in dualGapCheckerEntrySpecs
  has_spec hFinalize : "bwen_finalize_gap",
    bwenFinalizeGapSpec from hSat in dualGapCheckerEntrySpecs
  have hAddLo := has_of_specOr_left hAddLoC
  have hAddHi := has_of_specOr_left hAddHiC
  have hSubLo := has_of_specOr_left hSubLoC
  have hSubHi := has_of_specOr_left hSubHiC; have hSubHiComp := has_of_specOr_right hSubHiC
  have hMulLo := has_of_specOr_left hMulLoC
  have hMulHi := has_of_specOr_left hMulHiC
  have hDivLo := has_of_specOr_left hDivLoC
  have hSqrtHi := has_of_specOr_left hSqrtHiC
  have hDot := has_of_specOr_left hDotC
  have hPrimal := has_of_specOr_left hPrimalC; have hPrimalComp := has_of_specOr_right hPrimalC
  have hDual := has_of_specOr_left hDualC; have hDualComp := has_of_specOr_right hDualC
  have hKacz := has_of_specOr_left hKaczC; have hKaczComp := has_of_specOr_right hKaczC
  have hAlpha := has_of_specOr_left hAlphaC; have hAlphaComp := has_of_specOr_right hAlphaC
  have hRescale := has_of_specOr_left hRescaleC
  have hCheckVal := has_of_specOr_left hCheckValC
  exact ⟨SpecEntry.Impl.of (bwen_sgl_term_sq_wp Γ hSubHi hMulLo hMulHi),
    SpecEntry.Impl.of (bwen_sgl_bisect_alpha_wp Γ hDn hAddHi hSubHi hMulHi
      hDivLo hSqrtHi hDot hSglTerm),
    SpecEntry.Impl.of (impl_of_specOr (bwen_rescale_kaczmarz_project_wp Γ hDot)
      (bwen_rescale_kaczmarz_comp_wp Γ)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_rescale_compute_alpha_wp Γ hDn hDivLo hDot hPure hBisect)
      (bwen_rescale_compute_alpha_comp_wp Γ)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_rescale_dual_for_beta_wp Γ hSubLo hMulHi hDual hKacz hAlpha)
      (bwen_rescale_dual_for_beta_comp_wp Γ hDualComp hKaczComp hAlphaComp)),
    SpecEntry.Impl.of (bwen_rescale_dual_wp Γ hRescale),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_check_cert_validated_wp Γ hSubHi hMulHi hSqrtHi hPrimal hDual)
      (bwen_check_cert_validated_comp_wp Γ hSubHiComp hMulHi hSqrtHi hPrimalComp hDualComp)),
    SpecEntry.Impl.of (bwen_check_cert_wp Γ hValidate hCheckVal),
    SpecEntry.Impl.of (bwen_cert_screen_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
      hSqrtHi hDot hPure),
    SpecEntry.Impl.of (bwen_parse_prob_bytes_wp Γ hSz),
    SpecEntry.Impl.of (bwen_check_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_finalize_gap_wp Γ hSubHi hMulHi hSqrtHi),
    SpecEntry.Impl.of
      (bwen_check_bytes_wp Γ hValidate hPrimal hRescale hCheckCert hParse hFinalize),
    trivial⟩

#assert_std3 bwen_rescale_kaczmarz_comp_wp
#assert_std3 bwen_rescale_compute_alpha_comp_wp
#assert_std3 bwen_rescale_dual_for_beta_comp_wp
#assert_std3 bwen_check_cert_validated_comp_wp
#assert_std3 dualGapCheckerCoreCert
#assert_std3 dualGapCheckerEntryCert

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualRescaleCertComp
