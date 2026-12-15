/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.LeafPrimalWp`: WP Proof for `bwen_l0_vsolv_leaf_primal_upper`

Verifies function 8 of `bwen_l0_verified_solver.h` (`<= std3`, zero `sorry`) against
`bwenL0VsolvLeafPrimalUpperSpec` via `c0_subexpr!`-sliced loops (`lpuFitSub`, `lpuPenSub`):
1. Unconditional soundness: `ok = true → P.BoxFeas β ∧ unifiedL0Obj P lam0 β ≤ out'.P_hi`.
2. Completeness & tightness under `L0CompleteRegime`:
   `ok = true ∧ out'.P_hi ≤ unifiedL0Obj P lam0 β + l0LeafPrimalFpErr Rg M_lam0`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalWp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Soundness & Bitvector Index Helpers (`<= std3`) -/

private theorem bv64_mul_add_col {j nB i : BitVec 64} {n p : Nat}
    (hPn : nB.toNat = n) (hj : j.toNat < p) (hi : i.toNat < n)
    (hnM : n ≤ bwenMaxDim) (hpM : p ≤ l0VsolvMaxP) :
    (j * nB + i).toNat = j.toNat * n + i.toNat ∧ j.toNat * n + i.toNat < n * p := by
  unfold bwenMaxDim at hnM; unfold l0VsolvMaxP at hpM
  have hmul : (j * nB).toNat = j.toNat * n := by
    rw [BitVec.toNat_mul, hPn]
    have h1 := Nat.mul_le_mul (show j.toNat ≤ 4096 by omega) hnM
    exact Nat.mod_eq_of_lt (by omega)
  have hlt : j.toNat * n + i.toNat < n * p := by
    have h1 : (j.toNat + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
    rw [Nat.succ_mul] at h1; rw [Nat.mul_comm n p]; omega
  have hadd : (j * nB + i).toNat = j.toNat * n + i.toNat := by
    rw [BitVec.toNat_add, hmul]
    have h1 := Nat.mul_le_mul (show j.toNat ≤ 4096 by omega) hnM
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨hadd, hlt⟩

private theorem lpu_res_row_eq {P : UnifiedProb} (β : RVec P.p) (i : Fin P.n) :
    P.y i - rangeSum 0 P.p (fun q => P.X i q * β q) = P.res β i := by
  unfold UnifiedProb.res vecSub UnifiedProb.matVec rangeSum
  congr 1; exact finSum_congr fun q => by
    have : 0 ≤ q.val ∧ q.val < P.p := ⟨Nat.zero_le _, q.isLt⟩; simp [this]

private theorem lpu_rangeSum_zero {k : Nat} (f : Fin k → Rat) : rangeSum 0 0 f = 0 := by
  unfold rangeSum
  rw [finSum_congr (g := fun _ => (0 : Rat)) (fun q => by simp), finSum_zero]

private theorem lpu_rangeSum_full {k : Nat} (f : Fin k → Rat) : rangeSum 0 k f = finSum f := by
  unfold rangeSum
  exact finSum_congr fun q => by
    have : 0 ≤ q.val ∧ q.val < k := ⟨Nat.zero_le _, q.isLt⟩; simp [this]

private theorem unpack_ne_ninf_ivNextUp (x : BitVec 64) :
    unpackFloat .d (ivNextUp x) ≠ .infinity .negative := by
  intro hu
  have hnf : f64IsFinite (ivNextUp x) = false := by
    rw [Bool.eq_false_iff]; intro hf
    rw [f64IsFinite_iff_isFinite, hu] at hf; cases hf
  have hnan : isFloatNaN .d (ivNextUp x) = false := by unfold isFloatNaN; rw [hu]; rfl
  have hexp2047 : f64Exp (ivNextUp x) = 2047 := by
    have hge : 2047 ≤ f64Exp (ivNextUp x) := by
      by_cases hlt : f64Exp (ivNextUp x) < 2047
      · exact absurd ((f64IsFinite_iff_exp_lt _).mpr hlt) (by rw [hnf]; decide)
      · omega
    have hle : f64Exp (ivNextUp x) < 2048 := by
      unfold f64Exp; rw [BitVec.toNat_and]
      have := Nat.and_le_right (n := ((ivNextUp x) >>> 52).toNat)
        (m := (0x7FF#64 : BitVec 64).toNat)
      have h7 : (0x7FF#64 : BitVec 64).toNat = 2047 := rfl
      omega
    omega
  have hmant0 : f64Mant (ivNextUp x) = 0 := by
    have hnotgt : ¬(0x7FF0000000000000#64 < (ivNextUp x &&& 0x7FFFFFFFFFFFFFFF#64)) :=
      fun h => by have := (f64IsNaN_iff _).mpr h; rw [hnan] at this; cases this
    have hexp := f64AbsBits_eq_exp_mant (ivNextUp x)
    have hle : (ivNextUp x &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≤ 0x7FF0000000000000 := by
      by_cases hgt :
          (0x7FF0000000000000#64 : BitVec 64).toNat < (ivNextUp x &&& 0x7FFFFFFFFFFFFFFF#64).toNat
      · exact absurd (BitVec.lt_def.mpr hgt) hnotgt
      · simp only [BitVec.toNat_ofNat] at hgt; omega
    omega
  have habsEq : (ivNextUp x &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 2047 * 2 ^ 52 := by
    rw [f64AbsBits_eq_exp_mant, hexp2047, hmant0]
  have hlt64 := (ivNextUp x).isLt
  rw [f64AbsBits_toNat] at habsEq
  by_cases hlt : (ivNextUp x).toNat < 2 ^ 63
  · have hpi : ivNextUp x = 0x7FF0000000000000#64 := by
      apply BitVec.eq_of_toNat_eq; rw [Nat.mod_eq_of_lt hlt] at habsEq; exact habsEq
    rw [hpi, unpack_pinf] at hu; cases hu
  · have hni : ivNextUp x = 0xFFF0000000000000#64 := by
      apply BitVec.eq_of_toNat_eq
      have hmod : (ivNextUp x).toNat % 2 ^ 63 = (ivNextUp x).toNat - 2 ^ 63 := by omega
      rw [hmod] at habsEq; change (ivNextUp x).toNat = 2 ^ 63 + 2047 * 2 ^ 52; omega
    have hne : ivNextUp x ≠ 0xFFF0000000000000#64 := by
      unfold ivNextUp; dsimp only
      by_cases h1 : 0x7FF0000000000000#64 < (x &&& 0x7FFFFFFFFFFFFFFF#64)
      · simp only [h1, ↓reduceIte]; decide
      · simp only [h1, ↓reduceIte]
        have hleAbs : (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≤ 0x7FF0000000000000 := by
          by_cases hgt :
              (0x7FF0000000000000#64 : BitVec 64).toNat < (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat
          · exact absurd (BitVec.lt_def.mpr hgt) h1
          · simp only [BitVec.toNat_ofNat] at hgt; omega
        rw [f64AbsBits_toNat] at hleAbs
        by_cases h2 : x == 0x7FF0000000000000#64
        · simp only [h2, ↓reduceIte]; rw [beq_iff_eq.mp h2]; decide
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : (x &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64
          · simp only [h3, ↓reduceIte]; decide
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]
            by_cases h4 : (x &&& 0x8000000000000000#64) != 0#64
            · simp only [h4, ↓reduceIte]
              have hge63 : 2 ^ 63 ≤ x.toNat := (f64Sign_iff_ge x).mp
                ((f64Sign_iff_mask x).mpr (bne_iff_ne.mp h4))
              have hxlt := x.isLt
              by_cases h5 : (x - 1#64) == 0x8000000000000000#64
              · simp only [h5, ↓reduceIte]; decide
              · simp only [h5, Bool.false_eq_true, ↓reduceIte]
                intro heq; have heqN := congrArg BitVec.toNat heq
                rw [BitVec.toNat_sub] at heqN; simp only [BitVec.toNat_ofNat] at heqN; omega
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]
              have hlt63 : x.toNat < 2 ^ 63 := by
                by_cases hge : 2 ^ 63 ≤ x.toNat
                · exact absurd (bne_iff_ne.mpr ((f64Sign_iff_mask x).mp
                    ((f64Sign_iff_ge x).mpr hge))) h4
                · omega
              rw [Nat.mod_eq_of_lt hlt63] at hleAbs
              intro heq; have heqN := congrArg BitVec.toNat heq
              rw [BitVec.toNat_add] at heqN; simp only [BitVec.toNat_ofNat] at heqN; omega
    exact hne hni

private theorem f64IsFinite_operands_of_nextUp_add {a b r : BitVec 64}
    (hrel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true)
    (haNe : unpackFloat .d a ≠ .infinity .negative)
    (hbNe : unpackFloat .d b ≠ .infinity .negative) :
    f64IsFinite a = true ∧ f64IsFinite b = true := by
  rw [f64IsFinite_iff_isFinite a, f64IsFinite_iff_isFinite b]
  cases hua : unpackFloat .d a with
  | notANumber =>
    rw [hua] at hrel; unfold UnpackedFloat.add floatResultRel at hrel
    rw [f64IsFinite_ivNextUp_false_of_nan hrel] at hf; cases hf
  | infinity sa =>
    cases sa with
    | negative => exact absurd hua haNe
    | positive =>
      cases hub : unpackFloat .d b with
      | notANumber =>
        rw [hua, hub] at hrel; unfold UnpackedFloat.add floatResultRel at hrel
        rw [f64IsFinite_ivNextUp_false_of_nan hrel] at hf; cases hf
      | infinity sb =>
        cases sb with
        | negative => exact absurd hub hbNe
        | positive =>
          rw [hua, hub] at hrel
          have hpi : r = 0x7FF0000000000000#64 :=
            floatResultRel_eq_pack_of_res_not_nan hrel (by unfold UnpackedFloat.add; rfl)
          rw [hpi] at hf; exact absurd hf (by decide)
      | zero _ | finite _ _ _ _ =>
        rw [hua, hub] at hrel
        have hpi : r = 0x7FF0000000000000#64 :=
          floatResultRel_eq_pack_of_res_not_nan hrel (by unfold UnpackedFloat.add; rfl)
        rw [hpi] at hf; exact absurd hf (by decide)
  | zero _ | finite _ _ _ _ =>
    cases hub : unpackFloat .d b with
    | notANumber =>
      rw [hua, hub] at hrel; unfold UnpackedFloat.add floatResultRel at hrel
      rw [f64IsFinite_ivNextUp_false_of_nan hrel] at hf; cases hf
    | infinity sb =>
      cases sb with
      | negative => exact absurd hub hbNe
      | positive =>
        rw [hua, hub] at hrel
        have hpi : r = 0x7FF0000000000000#64 :=
          floatResultRel_eq_pack_of_res_not_nan hrel (by unfold UnpackedFloat.add; rfl)
        rw [hpi] at hf; exact absurd hf (by decide)
    | zero _ | finite _ _ _ _ => exact ⟨rfl, rfl⟩

private theorem unpack_ne_ninf_of_finite {a : BitVec 64} (ha : f64IsFinite a = true) :
    unpackFloat .d a ≠ .infinity .negative := by
  intro hu; rw [f64IsFinite_iff_isFinite, hu] at ha; cases ha

private theorem f64IsFinite_rhs_of_nextUp_nonneg_mul {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (haNN : 0 ≤ f64ValRat a)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true)
    (hbNe : unpackFloat .d b ≠ .infinity .negative) :
    f64IsFinite b = true := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  rw [f64IsFinite_iff_isFinite b]
  cases hua : unpackFloat .d a with
  | notANumber | infinity _ => rw [hua] at hfa; cases hfa
  | zero sa =>
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ =>
      rw [hua, hub] at hrel; unfold UnpackedFloat.mul floatResultRel at hrel
      rw [f64IsFinite_ivNextUp_false_of_nan hrel] at hf; cases hf
    | zero _ | finite _ _ _ _ => rfl
  | finite sa m e hm =>
    have hsa : sa = .positive := by
      rw [hua] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
      cases sa with
      | positive => rfl
      | negative =>
        exfalso
        have hmPos : (0 : Rat) < (m : Rat) := by
          have h1 : (1 : Rat) ≤ (m : Rat) := Rat.natCast_le_natCast.mpr hm; grind
        have hprod := rat_mul_pos hmPos (pow2Z_pos e)
        unfold signRat at hva; grind
    subst hsa
    cases hub : unpackFloat .d b with
    | notANumber =>
      rw [hua, hub] at hrel; unfold UnpackedFloat.mul floatResultRel at hrel
      rw [f64IsFinite_ivNextUp_false_of_nan hrel] at hf; cases hf
    | infinity sb =>
      cases sb with
      | negative => exact absurd hub hbNe
      | positive =>
        rw [hua, hub] at hrel
        have hpi : r = 0x7FF0000000000000#64 :=
          floatResultRel_eq_pack_of_res_not_nan hrel (by unfold UnpackedFloat.mul; rfl)
        rw [hpi] at hf; exact absurd hf (by decide)
    | zero _ | finite _ _ _ _ => rfl

private theorem rat_abs_le_max_of_mem_wp {x lo hi : Rat} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    x.abs ≤ if lo.abs > hi.abs then lo.abs else hi.abs := by
  rw [rat_abs_eq x, rat_abs_eq lo, rat_abs_eq hi]; split <;> split <;> split <;> grind

/-- Unconditional soundness for one row `i` of `leaf_primal_upper`. -/
private theorem lpu_fit_row_sound {rLo rHi fitHi rR2 rFit : BitVec 64} {resVal : Rat}
    (hrLoF : f64IsFinite rLo = true) (hrHiF : f64IsFinite rHi = true)
    (hfitF : f64IsFinite fitHi = true)
    (hrLoLe : f64ValRat rLo ≤ resVal) (hrHiGe : resVal ≤ f64ValRat rHi)
    (hR2 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
                       let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
                       if fcmpLeaf .gt .d aLo aHi then aLo else aHi))
      (unpackFloat .d (let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
                       let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
                       if fcmpLeaf .gt .d aLo aHi then aLo else aHi))) rR2)
    (hFit : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d fitHi)
      (unpackFloat .d (ivNextUp rR2))) rFit)
    (hr2F : f64IsFinite (ivNextUp rR2) = true) (hfitNewF : f64IsFinite (ivNextUp rFit) = true) :
    f64ValRat fitHi + ratSq resVal ≤ f64ValRat (ivNextUp rFit) := by
  let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
  let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
  let rAbs := if fcmpLeaf .gt .d aLo aHi then aLo else aHi
  have haLoF : f64IsFinite aLo = true := by rw [f64IsFinite_fabs]; exact hrLoF
  have haHiF : f64IsFinite aHi = true := by rw [f64IsFinite_fabs]; exact hrHiF
  have hrAbsF : f64IsFinite rAbs = true := by dsimp only [rAbs]; split <;> assumption
  have hrAbsGe : resVal.abs ≤ f64ValRat rAbs := by
    have hloV := f64ValRat_fabs rLo; have hhiV := f64ValRat_fabs rHi
    have hmax := rat_abs_le_max_of_mem_wp hrLoLe hrHiGe
    dsimp only [rAbs]; split
    · rename_i hgt
      have h := (fcmpLeaf_eq_rat_gt haLoF haHiF).mp hgt; rw [hloV, hhiV] at h
      rw [hloV]; rwa [ite_eq_left h] at hmax
    · rename_i hngt
      have hle : ¬((f64ValRat rLo).abs > (f64ValRat rHi).abs) := fun hgt => by
        rw [← hloV, ← hhiV] at hgt; exact hngt ((fcmpLeaf_eq_rat_gt haLoF haHiF).mpr hgt)
      rw [hhiV]; rwa [ite_eq_right hle] at hmax
  have hr2Ge := sound_nextUp_fmul hrAbsF hrAbsF hR2 hr2F
  have hfitGe := sound_nextUp_fadd hfitF hr2F hFit hfitNewF
  have hsq : ratSq resVal ≤ f64ValRat rAbs * f64ValRat rAbs := by
    rw [show ratSq resVal = resVal.abs * resVal.abs by
      unfold ratSq; rw [rat_abs_eq]; split <;> grind]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hrAbsGe hrAbsGe
  grind

/-- Unconditional soundness for one nonzero coordinate `j` in the penalty loop of
`leaf_primal_upper`. -/
private theorem lpu_pen_coord_sound {P : UnifiedProb} {lam0 : RVec P.p}
    {penHi bjW lamW rhoW lam0W rL1 rPen1 rB2 rRb2 rQ rPen2 rPen3 : BitVec 64}
    (j : Fin P.p) (hpenF : f64IsFinite penHi = true)
    (hbjF : f64IsFinite bjW = true) (hlamF : f64IsFinite lamW = true)
    (hlamEq : f64ValRat lamW = if 0 < f64ValRat bjW then P.lamPos j else P.lamNeg j)
    (hrhoF : f64IsFinite rhoW = true) (hrhoEq : f64ValRat rhoW = P.rho j)
    (hl0F : f64IsFinite lam0W = true) (hl0Eq : f64ValRat lam0W = lam0 j)
    (hL1 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d lamW)
      (unpackFloat .d (if 0 < f64ValRat bjW then bjW else bjW ^^^ 0x8000000000000000#64))) rL1)
    (hPen1 : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d penHi)
      (unpackFloat .d (ivNextUp rL1))) rPen1)
    (hB2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d bjW)
      (unpackFloat .d bjW)) rB2)
    (hRb2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d rhoW)
      (unpackFloat .d (ivNextUp rB2))) rRb2)
    (hQ : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d (ivNextUp rRb2))) rQ)
    (hPen2 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (ivNextUp rPen1)) (unpackFloat .d (ivNextUp rQ))) rPen2)
    (hPen3 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (ivNextUp rPen2)) (unpackFloat .d lam0W)) rPen3)
    (hp3F : f64IsFinite (ivNextUp rPen3) = true) :
    f64ValRat penHi + (P.penCoord j (f64ValRat bjW) + lam0 j) ≤ f64ValRat (ivNextUp rPen3) := by
  have hp2F : f64IsFinite (ivNextUp rPen2) = true :=
    (f64IsFinite_operands_of_nextUp_add hPen3 hp3F (unpack_ne_ninf_ivNextUp _)
      (unpack_ne_ninf_of_finite hl0F)).1
  have ⟨hp1F, hqF⟩ := f64IsFinite_operands_of_nextUp_add hPen2 hp2F
    (unpack_ne_ninf_ivNextUp _) (unpack_ne_ninf_ivNextUp _)
  have hl1F : f64IsFinite (ivNextUp rL1) = true :=
    (f64IsFinite_operands_of_nextUp_add hPen1 hp1F (unpack_ne_ninf_of_finite hpenF)
      (unpack_ne_ninf_ivNextUp _)).2
  have hrb2F : f64IsFinite (ivNextUp rRb2) = true :=
    f64IsFinite_rhs_of_nextUp_nonneg_mul LeafPrimalBound.f64IsFinite_half
      (by rw [f64ValRat_half]; exact Rat.le_of_lt (pow2Z_neg_one ▸ pow2Z_pos (-1)))
      hQ hqF (unpack_ne_ninf_ivNextUp _)
  have hb2F : f64IsFinite (ivNextUp rB2) = true :=
    f64IsFinite_rhs_of_nextUp_nonneg_mul hrhoF (hrhoEq ▸ P.hrho j)
      hRb2 hrb2F (unpack_ne_ninf_ivNextUp _)
  let abW := if 0 < f64ValRat bjW then bjW else bjW ^^^ 0x8000000000000000#64
  have habF : f64IsFinite abW = true := by
    dsimp only [abW]; split; exact hbjF; rw [f64IsFinite_fneg]; exact hbjF
  have hl1Exact : f64ValRat lamW * f64ValRat abW =
      P.lamPos j * ratPosPart (f64ValRat bjW) + P.lamNeg j * ratNegPart (f64ValRat bjW) := by
    rw [hlamEq]; dsimp only [abW]; unfold ratPosPart ratNegPart
    by_cases hpos : 0 < f64ValRat bjW
    · simp only [hpos, ↓reduceIte]; split <;> split <;> grind
    · simp only [hpos, ↓reduceIte, f64ValRat_neg]; split <;> split <;> grind
  have hl1Ge := sound_nextUp_fmul hlamF habF hL1 hl1F
  have hp1Ge := sound_nextUp_fadd hpenF hl1F hPen1 hp1F
  have hb2Ge := sound_nextUp_fmul hbjF hbjF hB2 hb2F
  have hrb2Ge := sound_nextUp_fmul hrhoF hb2F hRb2 hrb2F
  have hqGe := sound_nextUp_fmul LeafPrimalBound.f64IsFinite_half hrb2F hQ hqF
  rw [f64ValRat_half] at hqGe
  have hp2Ge := sound_nextUp_fadd hp1F hqF hPen2 hp2F
  have hp3Ge := sound_nextUp_fadd hp2F hl0F hPen3 hp3F
  have hqExact : (P.rho j / 2) * ratSq (f64ValRat bjW) ≤ f64ValRat (ivNextUp rQ) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hb2Ge (P.hrho j)
    rw [hrhoEq] at hrb2Ge; unfold ratSq; grind
  unfold UnifiedProb.penCoord; rw [hl1Exact] at hl1Ge; rw [hl0Eq] at hp3Ge; grind

private theorem lpu_half_fit_alg {n p : Nat} {Mr Δr : Rat}
    (hnLe : (n : Rat) ≤ pow2Z 20) (hpLe : (p : Rat) ≤ pow2Z 12)
    (hMr0 : 0 ≤ Mr) (hMr413 : Mr ≤ pow2Z 413)
    (hΔEq : Δr = (p : Rat) * (20 * u64 * Mr + 20 * eta64)) :
    let r2Max := ratSq (Mr + Δr)
    let fitRowErr := 2 * Mr * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
    0 ≤ Δr ∧
    (n : Rat) * r2Max + (n : Rat) * (fitRowErr + (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)) ≤
      pow2Z 851 := by
  intro r2Max fitRowErr
  have hu0 : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
  have he0 : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
  have hn0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have hp0 : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
  have h20u := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) hu0 h20 u64_le_pow2Z (c := -48) (by decide)
  have h20e := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) he0 h20 eta64_le_pow2Z
    (c := -1070) (by decide)
  have hp20u : (p : Rat) * (20 * u64) ≤ 1 / 16 :=
    Rat.le_trans
      (pow2Z_mul_le hp0 (Rat.mul_nonneg (by decide) hu0) hpLe h20u (c := -36) (by decide))
      (pow2Z_neg4_eq ▸ pow2Z_le_of_le (by decide))
  have hp20e := pow2Z_mul_le hp0 (Rat.mul_nonneg (by decide) he0) hpLe h20e (c := -1057) (by decide)
  have hΔ0 : 0 ≤ Δr := hΔEq ▸ Rat.mul_nonneg hp0
    (Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hu0) hMr0)
      (Rat.mul_nonneg (by decide) he0))
  have hMrΔ414 : Mr + Δr ≤ pow2Z 414 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp20u hMr0
    have he := pow2Z_le_of_le (by decide : (-1057 : Int) ≤ 412)
    have h413 : pow2Z 413 = 2 * pow2Z 412 := pow2Z_add_one 412
    have h414 : pow2Z 414 = 2 * pow2Z 413 := pow2Z_add_one 413
    have := pow2Z_pos 413; rw [hΔEq, h414]; grind
  have hr2Max828 : r2Max ≤ pow2Z 828 :=
    pow2Z_mul_le (Rat.add_nonneg hMr0 hΔ0) (Rat.add_nonneg hMr0 hΔ0) hMrΔ414 hMrΔ414
      (c := 828) (by decide)
  have hnr : (n : Rat) * r2Max ≤ pow2Z 848 :=
    pow2Z_mul_le hn0 (ratSq_nonneg _) hnLe hr2Max828 (c := 848) (by decide)
  have hfr829 : fitRowErr ≤ pow2Z 829 := by
    have h1 : 2 * Mr * Δr + ratSq Δr ≤ r2Max := by
      have := ratSq_nonneg Mr; unfold r2Max ratSq at *; grind
    have h4uH : 4 * u64 ≤ 1 / 2 := by
      rw [four_u64_eq, ← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
    have hmul := Rat.mul_le_mul_of_nonneg_right h4uH (ratSq_nonneg (Mr + Δr))
    have h4e : 4 * eta64 ≤ pow2Z 827 := four_eta64_eq ▸ pow2Z_le_of_le (by decide)
    have h828 : pow2Z 828 = 2 * pow2Z 827 := pow2Z_add_one 827
    have h829 : pow2Z 829 = 2 * pow2Z 828 := pow2Z_add_one 828
    dsimp only [fitRowErr, r2Max] at hr2Max828 hmul ⊢; grind
  have h8u : 8 * u64 ≤ pow2Z (-50) := by
    have := four_u64_eq
    have : pow2Z (-50) = 2 * pow2Z (-51) := by
      rw [show (-50 : Int) = -51 + 1 by decide, pow2Z_add_one]
    grind
  have h8e : 8 * eta64 ≤ pow2Z (-1072) := by
    have := four_eta64_eq
    have : pow2Z (-1072) = 2 * pow2Z (-1073) := by
      rw [show (-1072 : Int) = -1073 + 1 by decide, pow2Z_add_one]
    grind
  have ha := pow2Z_mul_le (Rat.mul_nonneg (by decide) hu0) (Rat.mul_nonneg hn0 (ratSq_nonneg _))
    h8u hnr (c := 798) (by decide)
  have hb := pow2Z_sum_le ha h8e (k := 798) (c := 799) (by decide) (by decide) (by decide)
  have htot := pow2Z_sum_le hfr829 hb (k := 829) (c := 830) (by decide) (by decide) (by decide)
  have hnn : 0 ≤ fitRowErr + (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64) :=
    Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hMr0) hΔ0) (ratSq_nonneg _))
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hu0) (ratSq_nonneg _)))
      (Rat.mul_nonneg (by decide) he0))
      (Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hu0)
        (Rat.mul_nonneg hn0 (ratSq_nonneg _))) (Rat.mul_nonneg (by decide) he0))
  have hc := pow2Z_mul_le hn0 hnn hnLe htot (c := 850) (by decide)
  exact ⟨hΔ0, pow2Z_sum_le hnr hc (k := 850) (c := 851) (by decide) (by decide) (by decide)⟩

private theorem lpu_half_fit_finite {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (_hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {β : RVec P.p} (hβ : P.BoxFeas β) {fitHi rHalf : BitVec 64}
    (hfitF : f64IsFinite fitHi = true)
    (hHalf : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d fitHi)) rHalf)
    (hFitL : normSq (P.res β) ≤ f64ValRat fitHi)
    (hFitU :
      let Δr := l0LeafPrimalResErr R
      let r2Max := ratSq (R.M_r + Δr)
      let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
      f64ValRat fitHi ≤ normSq (P.res β) +
        (P.n : Rat) * (fitRowErr + (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64))) :
    f64IsFinite (ivNextUp rHalf) = true := by
  have ⟨hΔ0, h851⟩ := lpu_half_fit_alg (n := P.n) (p := P.p)
    (by rw [pow2Z_20_eq]; exact Rat.natCast_le_natCast.mpr R.hDims.2.1)
    (by rw [pow2Z_12_eq]; exact Rat.natCast_le_natCast.mpr hL0.2.2.1)
    R.M_r_nonneg (l0_regime_pow2_bounds R hL0.2.2.1).1 rfl
  have hNormSqLe : normSq (P.res β) ≤ (P.n : Rat) * ratSq (R.M_r + l0LeafPrimalResErr R) := by
    have h1 : normSq (P.res β) ≤ finSum (fun _ : Fin P.n => ratSq (R.M_r + l0LeafPrimalResErr R)) :=
      finSum_le fun i => by
        have h := leaf_primal_res_partial_abs (R := R) hβ i P.p (Nat.le_refl P.p)
        rw [lpu_res_row_eq] at h
        have hle : (P.res β i).abs ≤ R.M_r + l0LeafPrimalResErr R := by
          unfold l0LeafPrimalResErr; have := hΔ0; grind
        rw [show ratSq (P.res β i) = ratSq (P.res β i).abs by
          unfold ratSq; rw [rat_abs_eq]; split <;> grind]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hle hle
    rwa [finSum_const] at h1
  have hFitNN : 0 ≤ f64ValRat fitHi := Rat.le_trans (normSq_nonneg _) hFitL
  have hHalfNN : 0 ≤ f64ValRat 0x3FE0000000000000#64 * f64ValRat fitHi := by
    rw [f64ValRat_half]; exact Rat.mul_nonneg (Rat.le_of_lt (pow2Z_neg_one ▸ pow2Z_pos (-1))) hFitNN
  have hFit851 : f64ValRat fitHi ≤ pow2Z 851 :=
    Rat.le_trans hFitU (Rat.le_trans (Rat.add_le_add_right.mpr hNormSqLe) h851)
  have hHalfBd : (f64ValRat 0x3FE0000000000000#64 * f64ValRat fitHi).abs ≤ pow2Z 851 := by
    rw [rat_abs_eq, ite_eq_left hHalfNN, f64ValRat_half]; have := pow2Z_pos 851; grind
  exact (ivNextUp_fmul_tight LeafPrimalBound.f64IsFinite_half hfitF hHalf
    (Rat.le_trans hHalfBd (pow2Z_le_of_le (by decide)))).1

private theorem wp_ld_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_ld_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_st_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem wp_st_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem wp_blocks_get_here {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ts : List Ty} {ss : List (List Ty)}
    {b : Tup Val ts → Expr Val Cont rs} {bs : Blocks Val Cont rs ss}
    {xs : Tup Val ts} (h : wp Γ Q X (b xs) m) :
    wp Γ Q X ((Blocks.cons b bs).get Member.here xs) m := h

private theorem bv64_mul8_eq (j : BitVec 64) : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]

private theorem bv64_addr_idx (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) := congrArg (base + ·) (bv64_mul8_eq j)

private theorem bv64_addr_zero (base : BitVec 64) : base = base + BitVec.ofNat 64 (8 * 0) := by
  simp

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem lpu_step_ok {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {Rrest : Mem 64 → Prop} {mem : Mem 64}
    {pHi : BitVec 64} {a1 : Arg Val i64} {v1 : Arg Val f64}
    (hm : LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs out0 Rrest mem)
    (ha1 : a1.val = outPtr + 8#64) (hv1 : v1.val = pHi)
    (hQ : ∀ m', LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs
      { out0 with P_hi := pHi } Rrest m' → Q (true, ()) m') :
    wp Γ Q X (.store (t := f64) v1 a1 (.ret (.imm true, ()))) mem := by
  unfold LpuExpMem at hm
  refine wp_st_f64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
    out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] 1 (fperm% hm) ha1
    (list_lt 9 rfl (by decide)) fun m1 hm1 => ?_
  dsimp only [List.set] at hm1; rw [hv1] at hm1
  exact hQ m1 (by unfold LpuExpMem; exact fperm% hm1)

private theorem lpu_step_err {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {Rrest : Mem 64 → Prop} {mem : Mem 64}
    {e : BitVec 64} {a1 aOut : Arg Val i64} {v1 : Arg Val i64} {hbc : i64.size = f64.size}
    (hm : LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs out0 Rrest mem)
    (ha1 : a1.val = outPtr + 64#64) (hv1 : v1.val = e) (haOut : aOut.val = outPtr)
    (hQ : ∀ m', LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs
      { out0 with P_hi := ivPInfBits, errCode := e } Rrest m' → Q (false, ()) m') :
    wp Γ Q X (.store (t := i64) v1 a1
      (.let_ { sig := [i64], code := .bitcast i64 f64 hbc, args := (.imm ivPInfBits, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .add i64, args := (aOut, .imm 8#64, ()) } fun p2 =>
       .store (t := f64) (.var p.1) (.var p2.1) (.ret (.imm false, ())))) mem := by
  unfold LpuExpMem at hm
  refine wp_st_i64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
    out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] 8 (fperm% hm) ha1
    (list_lt 9 rfl (by decide)) fun m1 hm1 => ?_
  dsimp only [List.set] at hm1; fsteps_straight
  refine wp_st_f64 outPtr _ 1 hm1 (by simp [haOut]) (list_lt 9 rfl (by decide))
    fun m2 hm2 => ?_
  dsimp only [List.set] at hm2; rw [hv1] at hm2; fsteps_straight
  exact hQ m2 (by unfold LpuExpMem; exact fperm% hm2)

private theorem lpu_pen_zero_step_tight {p j : Nat} {Mpen1 Mρ : Rat}
    (hMpen1NN : 0 ≤ Mpen1) (hMρ : 0 ≤ Mρ) :
    (j : Rat) *
      (32 * u64 * Mpen1 + (32 + 4 * Mρ) * eta64 + 16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64) ≤
    ((j + 1 : Nat) : Rat) *
      (32 * u64 * Mpen1 + (32 + 4 * Mρ) * eta64 + 16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64) := by
  have hu0 : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
  have he0 : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
  have hnn : 0 ≤ 32 * u64 * Mpen1 + (32 + 4 * Mρ) * eta64 +
      16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64 :=
    Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hu0) hMpen1NN)
      (Rat.mul_nonneg (by grind) he0))
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hu0)
        (Rat.mul_nonneg Rat.natCast_nonneg hMpen1NN)))
      (Rat.mul_nonneg (by decide) he0)
  have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by rw [Rat.natCast_add]; rfl
  exact Rat.mul_le_mul_of_nonneg_right (by rw [hcast]; grind) hnn

private theorem lpu_res_zero_step_tight {j : Nat} {Mr : Rat} (hMr : 0 ≤ Mr) :
    (j : Rat) * (20 * u64 * Mr + 20 * eta64) ≤
    ((j + 1 : Nat) : Rat) * (20 * u64 * Mr + 20 * eta64) := by
  have hnn : 0 ≤ 20 * u64 * Mr + 20 * eta64 :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos)) hMr)
      (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))
  have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by rw [Rat.natCast_add]; rfl
  exact Rat.mul_le_mul_of_nonneg_right (by rw [hcast]; grind) hnn

private def LpuReg (P : UnifiedProb) (lam0 : RVec P.p) (betaWs : List (BitVec 64)) : Prop :=
  ∃ (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64))

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) for `leaf_primal_upper` -/

private c0_subexpr! lpuFitSub from bwen_l0_vsolv_leaf_primal_upper_body at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! lpuPenSub from lpuFitSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_call "f64_next_up", callSkip 1, to_jnz 1, jnzT]

/-! ## 3. Phase 3: Penalty Loop & Final `P_hi` (`lpu_pen_loop_wp`) -/

private theorem lpu_pen_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec)
    {probPtr lam0Ptr betaPtr outPtr pBV halfFitHi fitHi rHalf : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws betaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {Rrest : Mem 64 → Prop}
    {mem : Mem 64}
    (hpBV : pBV = ps.p) (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p) (hbetaLen : betaWs.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (hBetaFin : ∀ k : Fin P.p, f64IsFinite (betaWs.getD k.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hfitF : f64IsFinite fitHi = true)
    (hHalfEq : halfFitHi = ivNextUp rHalf)
    (hHalfF : f64IsFinite halfFitHi = true)
    (hHalfRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d fitHi)) rHalf)
    (hFitL : normSq (P.res (fun j => f64ValRat (betaWs.getD j.val 0#64))) ≤ f64ValRat fitHi)
    (hFitU : ∀ (loVal hiVal : RVec P.p)
      (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
      (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      let Δr := l0LeafPrimalResErr Rg
      let r2Max := ratSq (Rg.M_r + Δr)
      let fitRowErr := 2 * Rg.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
      f64ValRat fitHi ≤ normSq (P.res (fun j => f64ValRat (betaWs.getD j.val 0#64))) +
        ((P.n : Rat) * fitRowErr +
          (P.n : Rat) * (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64)))
    (hmExp : LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs out0 Rrest mem)
    (hRetErr : ∀ (e : BitVec 64) (m' : Mem 64),
      LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs
        { out0 with P_hi := ivPInfBits, errCode := e } Rrest m' →
      ¬LpuReg P lam0 betaWs → Q (false, ()) m')
    (hRetOk : ∀ (pHi : BitVec 64) (m' : Mem 64),
      LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs
        { out0 with P_hi := pHi } Rrest m' →
      f64IsFinite pHi = true →
      unifiedL0Obj P lam0 (fun j => f64ValRat (betaWs.getD j.val 0#64)) ≤ f64ValRat pHi →
      (∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        f64ValRat pHi ≤
          unifiedL0Obj P lam0 (fun j => f64ValRat (betaWs.getD j.val 0#64)) +
            l0LeafPrimalFpErr Rg M_lam0) →
      Q (true, ()) m') :
    wp Γ Q X (lpuPenSub probPtr lam0Ptr betaPtr outPtr pBV halfFitHi) mem := by
  subst hpBV; subst hHalfEq
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hlpLen : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnLen : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoLen : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoordVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hHalfGe := sound_nextUp_fmul LeafPrimalBound.f64IsFinite_half hfitF hHalfRel hHalfF
  rw [f64ValRat_half] at hHalfGe
  have hmU := hmExp; unfold LpuExpMem at hmU
  unfold lpuPenSub
  refine wp_loop_inv_same (ts := [i64, f64])
    (fun (j, penHi, ()) => j.toNat ≤ P.p ∧ f64IsFinite penHi = true ∧
      rangeSum 0 j.toNat (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
        f64ValRat penHi ∧
      ∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        let M_pen1 := l0LeafCoordPenMax Rg M_lam0
        let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * Rg.M_ρ) * eta64
        let penStepErr := penCoordErr + 16 * u64 * ((P.p : Rat) * M_pen1) + 16 * eta64
        f64ValRat penHi ≤
          rangeSum 0 j.toNat (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
          (j.toNat : Rat) * penStepErr)
    (fun (j, _, ()) => P.p - j.toNat)
    (fun J3 hJ3 => ?_) (fun J3 (j, penHi, ()) hinv3 ih3 => ?_)
  · fsteps_straight
    exact hJ3 (0#64, 0#64, ()) ⟨Nat.zero_le _, f64IsFinite_zero,
      by rw [f64ValRat_zero, show (0#64 : BitVec 64).toNat = 0 from rfl, lpu_rangeSum_zero]
         exact Rat.le_refl,
      fun _ _ _ _ _ _ _ _ => by
        rw [f64ValRat_zero, show (0#64 : BitVec 64).toNat = 0 from rfl, lpu_rangeSum_zero]
        simp; grind⟩
  · rcases hinv3 with ⟨hjLe, hpenF, hpenL, hpenU⟩
    fsteps_straight; fguard => hjLtBv hjGeBv
    · have hjLt : j.toNat < P.p := hPp ▸ hjLtBv
      have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
      let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
      have hbe : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
        getElem_eq_getD betaWs 0#64 (by omega) rfl
      have hbF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := hbe ▸ hBetaFin jFin
      fsteps_straight
      refine wp_ld_f64 betaPtr betaWs j.toNat (fperm% hmU) (bv64_addr_idx betaPtr j) (by omega) ?_
      c0_hstep; fsteps_straight
      have hJ3Step : ∀ penN : BitVec 64,
          ((f64IsFinite penN = true →
            rangeSum 0 (j.toNat + 1)
              (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤ f64ValRat penN) ∧
          (∀ (loVal hiVal : RVec P.p)
            (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
            (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
            (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
            L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
            let M_pen1 := l0LeafCoordPenMax Rg M_lam0
            let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * Rg.M_ρ) * eta64
            let penStepErr := penCoordErr + 16 * u64 * ((P.p : Rat) * M_pen1) + 16 * eta64
            f64IsFinite penN = true ∧
            f64ValRat penN ≤
              rangeSum 0 (j.toNat + 1)
                (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
              ((j.toNat + 1 : Nat) : Rat) * penStepErr)) →
          J (penN, ()) mem := fun penN ⟨hS, hT⟩ => by
        apply hJ (penN, ()) mem; apply wp_blocks_get_here; fsteps_straight
        fguard => hNFm hInfm
        · fsteps_straight
          have hNF := (f64IsFinite_iff_expMask penN).mpr hNFm
          exact ih3 (j + 1, penN, ()) (by dsimp only; rw [hj1]; omega)
            (by dsimp only; rw [hj1]; exact ⟨by omega, hNF, hS hNF,
                  fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg =>
                    (hT loVal hiVal hlo hhi hcurv Rg M_lam0 hReg).2⟩)
        · fsteps_straight
          refine lpu_step_err hmExp rfl rfl rfl fun m' hm' => hRetErr bwenErrPrimalNonfin m' hm' ?_
          rintro ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, _, _⟩
          exact ((f64IsFinite_iff_expMask _).mp
            (hT loVal hiVal hlo hhi hcurv Rg M_lam0 hReg).1) hInfm
      fguard => hbNeCmp hbEqCmp
      · have hbNe : β jFin ≠ 0 := by
          dsimp only [β]; rw [← hbe]; exact (fcmpLeaf_ne_zero_iff hbF).mp hbNeCmp
        have hrhoE : pb.rhoWs[j.toNat]'(by omega) = pb.rhoWs.getD j.toNat 0#64 :=
          getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl
        have hl0E : lam0Ws[j.toNat]'(by omega) = lam0Ws.getD j.toNat 0#64 :=
          getElem_eq_getD lam0Ws 0#64 (by omega) rfl
        have hlpE : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD j.toNat 0#64 :=
          getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
        have hlnE : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD j.toNat 0#64 :=
          getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
        have hrhoF : f64IsFinite (pb.rhoWs[j.toNat]'(by omega)) = true :=
          hrhoE ▸ (hCoordVal jFin).2.2.2.2.1
        have hrhoV : f64ValRat (pb.rhoWs[j.toNat]'(by omega)) = P.rho jFin :=
          hrhoE ▸ (hCoordVal jFin).2.2.2.2.2.1
        have hl0F : f64IsFinite (lam0Ws[j.toNat]'(by omega)) = true := hl0E ▸ (hlamVal jFin).1
        have hl0V : f64ValRat (lam0Ws[j.toNat]'(by omega)) = lam0 jFin := hl0E ▸ (hlamVal jFin).2
        c0_hstep; fsteps_straight
        have hPen1Join : ∀ (pen1 : BitVec 64),
            (∃ (lamW rL1 rPen1 : BitVec 64),
              pen1 = ivNextUp rPen1 ∧ f64IsFinite lamW = true ∧
              f64ValRat lamW = (if 0 < β jFin then P.lamPos jFin else P.lamNeg jFin) ∧
              floatResultRel .d (UnpackedFloat.mul .binary64
                (unpackFloat .d lamW)
                (unpackFloat .d (if 0 < β jFin then betaWs[j.toNat]'(by omega)
                  else (betaWs[j.toNat]'(by omega)) ^^^ 0x8000000000000000#64))) rL1 ∧
              floatResultRel .d (UnpackedFloat.add .binary64
                (unpackFloat .d penHi) (unpackFloat .d (ivNextUp rL1))) rPen1) →
            J (pen1, ()) mem := fun pen1 ⟨lamW, rL1, rPen1, hpeq, hlamF, hlamEq, hL1, hP1⟩ => by
          subst hpeq
          apply hJ (ivNextUp rPen1, ()) mem; apply wp_blocks_get_here; fsteps_straight
          rename_i hB2; c0_hcall hUp; dsimp only [f64NextUpSpec]; fsteps_straight
          refine wp_ld_i64 probPtr _ 7 (fperm% hmU) rfl (list_lt 13 rfl (by decide)) ?_
          fsteps_straight
          refine wp_ld_f64 ps.pRho pb.rhoWs j.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
          fsteps_straight
          rename_i hRb2; c0_hcall hUp; dsimp only [f64NextUpSpec]; fsteps_straight
          rename_i hQr; c0_hcall hUp; dsimp only [f64NextUpSpec]; fsteps_straight
          rename_i hP2; c0_hcall hUp; dsimp only [f64NextUpSpec]; fsteps_straight
          refine wp_ld_f64 lam0Ptr lam0Ws j.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
          fsteps_straight
          rename_i hP3; c0_hcall hUp; dsimp only [f64NextUpSpec]
          refine hJ3Step _ ⟨fun hp3F => ?_, fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg => ?_⟩
          · have hβj : β jFin = f64ValRat (betaWs[j.toNat]'(by omega)) := by
              dsimp only [β, jFin]; rw [hbe]
            have hS := lpu_pen_coord_sound (P := P) (lam0 := lam0) jFin hpenF
              hbF hlamF (by rwa [← hβj]) hrhoF hrhoV hl0F hl0V (by rwa [← hβj])
              hP1 hB2 hRb2 hQr hP2 hP3 hp3F
            have hstep := rangeSum_step (Nat.zero_le _) hjLt
              (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q)
            have hbNe' : β ⟨j.toNat, hjLt⟩ ≠ 0 := hbNe
            rw [hstep]; simp only [hbNe', ↓reduceIte]
            rw [hbe] at hS; dsimp only [β, jFin] at hS ⊢; grind
          · have hT := leaf_primal_pen_coord_step hL0Val hReg hBoxFeas jFin hpenF
              hbF (by rw [hbe]) hbNe hlamF hlamEq hrhoF hrhoV hl0F hl0V
              hL1 hP1 hB2 hRb2 hQr hP2 hP3 hpenL (hpenU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg)
            exact ⟨hT.1, hT.2.2⟩
        fguard => hbGtCmp hbLeCmp
        · fsteps_straight
          refine wp_ld_i64 probPtr _ 5 (fperm% hmU) rfl (list_lt 13 rfl (by decide)) ?_
          fsteps_straight
          refine wp_ld_f64 ps.pLamPos pb.lpWs j.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
          fsteps_straight
          rename_i hL1; c0_hcall hUp; dsimp only [f64NextUpSpec]; fsteps_straight
          rename_i hP1; c0_hcall hUp; dsimp only [f64NextUpSpec]
          have hpos : 0 < β jFin := by
            dsimp only [β]; rw [← hbe]; exact (fcmpLeaf_gt_zero_iff hbF).mp hbGtCmp
          have hlpF : f64IsFinite (pb.lpWs[j.toNat]'(by omega)) = true := hlpE ▸ (hCoordVal jFin).1
          have hlpV : f64ValRat (pb.lpWs[j.toNat]'(by omega)) = P.lamPos jFin :=
            hlpE ▸ (hCoordVal jFin).2.1
          exact hPen1Join _ ⟨_, _, _, rfl, hlpF, by simp [hpos, hlpV],
            by simp only [hpos, ↓reduceIte]; exact hL1, hP1⟩
        · fsteps_straight
          refine wp_ld_i64 probPtr _ 6 (fperm% hmU) rfl (list_lt 13 rfl (by decide)) ?_
          fsteps_straight
          refine wp_ld_f64 ps.pLamNeg pb.lnWs j.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
          fsteps_straight
          rename_i hL1; c0_hcall hUp; dsimp only [f64NextUpSpec]; fsteps_straight
          rename_i hP1; c0_hcall hUp; dsimp only [f64NextUpSpec]
          have hnpos : ¬(0 < β jFin) := fun hp =>
            Bool.noConfusion (((fcmpLeaf_gt_zero_iff hbF).mpr
              (by dsimp only [β] at hp; rwa [hbe])).symm.trans hbLeCmp)
          have hlnF : f64IsFinite (pb.lnWs[j.toNat]'(by omega)) = true :=
            hlnE ▸ (hCoordVal jFin).2.2.1
          have hlnV : f64ValRat (pb.lnWs[j.toNat]'(by omega)) = P.lamNeg jFin :=
            hlnE ▸ (hCoordVal jFin).2.2.2.1
          exact hPen1Join _ ⟨_, _, _, rfl, hlnF, by simp [hnpos, hlnV],
            by simp only [hnpos, ↓reduceIte]; exact hL1, hP1⟩
      · have hb0 : β jFin = 0 := Classical.byContradiction fun hnz =>
          Bool.noConfusion (((fcmpLeaf_ne_zero_iff hbF).mpr
            (by dsimp only [β] at hnz; rwa [hbe])).symm.trans hbEqCmp)
        have hstep :
            rangeSum 0 (j.toNat + 1) (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) =
            rangeSum 0 j.toNat (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) := by
          rw [rangeSum_step (Nat.zero_le _) hjLt
            (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q)]
          have hb0' : β ⟨j.toNat, hjLt⟩ = 0 := hb0
          simp only [hb0', unifiedL0_penCoord_zero, ↓reduceIte]; grind
        refine hJ3Step penHi ⟨fun _ => by rw [hstep]; exact hpenL,
          fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg => ⟨hpenF, ?_⟩⟩
        have hU := hpenU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
        have hMpen1NN : 0 ≤ l0LeafCoordPenMax Rg M_lam0 := by
          unfold l0LeafCoordPenMax
          exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg Rg.hMlam Rg.hMβ)
            (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (pow2Z_neg_one ▸ pow2Z_pos (-1))) Rg.hMρ)
              (ratSq_nonneg Rg.M_β))) hReg.1
        rw [hstep]
        exact Rat.le_trans hU (Rat.add_le_add_left.mpr (lpu_pen_zero_step_tight hMpen1NN Rg.hMρ))
    · have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGeBv)
      fsteps_straight; rename_i hTotRel; c0_hcall hUp; dsimp only [f64NextUpSpec]; fsteps_straight
      fguard => hpFinm hpInfm
      · fsteps_straight
        rw [hjEq, lpu_rangeSum_full] at hpenL
        have hpHiF := (f64IsFinite_iff_expMask _).mpr hpFinm
        have hpGe := sound_nextUp_fadd hHalfF hpenF hTotRel hpHiF
        have hObjEq : unifiedL0Obj P lam0 β = (1 / 2) * normSq (P.res β) +
            finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) := by
          unfold unifiedL0Obj; congr 1; exact finSum_congr fun q => by grind
        refine lpu_step_ok hmExp rfl rfl fun m' hm' => hRetOk (ivNextUp _) m' hm' hpHiF
          (by rw [hObjEq]; grind) fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg => ?_
        have hPenU := hpenU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
        rw [hjEq, lpu_rangeSum_full] at hPenU
        exact (leaf_primal_final_step hL0Val hReg hBoxFeas hfitF hpenF hHalfRel hTotRel hFitL
          (hFitU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg) hpenL hPenU).2.2.2
      · fsteps_straight
        refine lpu_step_err hmExp rfl rfl rfl fun m' hm' => hRetErr bwenErrPrimalNonfin m' hm' ?_
        rintro ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, _, _⟩
        rw [hjEq, lpu_rangeSum_full] at hpenL
        have hPenU := hpenU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
        rw [hjEq, lpu_rangeSum_full] at hPenU
        have hFin := leaf_primal_final_step hL0Val hReg hBoxFeas hfitF hpenF hHalfRel hTotRel hFitL
          (hFitU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg) hpenL hPenU
        exact ((f64IsFinite_iff_expMask _).mp hFin.2.1) hpInfm

/-! ## 4. Phase 2: Residual Norm-Squared Loop & `half_fit_hi` (`lpu_fit_loop_wp`) -/

private theorem lpu_fit_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    {probPtr lam0Ptr betaPtr outPtr nBV pBV jDead : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws betaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {Rrest : Mem 64 → Prop}
    {mem : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p) (hbetaLen : betaWs.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (hBetaFin : ∀ k : Fin P.p, f64IsFinite (betaWs.getD k.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hmExp : LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs out0 Rrest mem)
    (hRetErr : ∀ (e : BitVec 64) (m' : Mem 64),
      LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs
        { out0 with P_hi := ivPInfBits, errCode := e } Rrest m' →
      ¬LpuReg P lam0 betaWs → Q (false, ()) m')
    (hRetOk : ∀ (pHi : BitVec 64) (m' : Mem 64),
      LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs
        { out0 with P_hi := pHi } Rrest m' →
      f64IsFinite pHi = true →
      unifiedL0Obj P lam0 (fun j => f64ValRat (betaWs.getD j.val 0#64)) ≤ f64ValRat pHi →
      (∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        f64ValRat pHi ≤
          unifiedL0Obj P lam0 (fun j => f64ValRat (betaWs.getD j.val 0#64)) +
            l0LeafPrimalFpErr Rg M_lam0) →
      Q (true, ()) m') :
    wp Γ Q X (lpuFitSub probPtr lam0Ptr betaPtr outPtr nBV pBV jDead) mem := by
  subst hnBV; subst hpBV
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hxLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hyLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hyVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hmU := hmExp; unfold LpuExpMem at hmU
  unfold lpuFitSub
  refine wp_loop_inv_same (ts := [i64, f64, i64])
    (fun (_, fitHi, i, ()) => i.toNat ≤ P.n ∧ f64IsFinite fitHi = true ∧
      rangeSum 0 i.toNat (fun k => ratSq (P.res β k)) ≤ f64ValRat fitHi ∧
      ∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        let Δr := l0LeafPrimalResErr Rg
        let r2Max := ratSq (Rg.M_r + Δr)
        let fitRowErr := 2 * Rg.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
        f64ValRat fitHi ≤ rangeSum 0 i.toNat (fun k => ratSq (P.res β k)) +
          (i.toNat : Rat) *
            (fitRowErr + (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64)))
    (fun (_, _, i, ()) => P.n - i.toNat)
    (fun J2 hJ2 => ?_) (fun J2 (_, fitHi, i, ()) hinv2 ih2 => ?_)
  · fsteps_straight
    exact hJ2 (jDead, 0#64, 0#64, ()) ⟨Nat.zero_le _, f64IsFinite_zero,
      by rw [f64ValRat_zero, show (0#64 : BitVec 64).toNat = 0 from rfl, lpu_rangeSum_zero]
         exact Rat.le_refl,
      fun _ _ _ _ _ _ _ _ => by
        rw [f64ValRat_zero, show (0#64 : BitVec 64).toNat = 0 from rfl, lpu_rangeSum_zero]
        simp; grind⟩
  · rcases hinv2 with ⟨hiLe, hfitF, hfitL, hfitU⟩
    fsteps_straight; fguard => hiLtBv hiGeBv
    · have hiLt : i.toNat < P.n := hPn ▸ hiLtBv
      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
      let iFin : Fin P.n := ⟨i.toNat, hiLt⟩
      have hyE : pb.yWs[i.toNat]'(by omega) = pb.yWs.getD i.toNat 0#64 :=
        getElem_eq_getD pb.yWs 0#64 (by omega) rfl
      fsteps_straight
      refine wp_ld_i64 probPtr _ 4 (fperm% hmU) rfl (list_lt 13 rfl (by decide)) ?_; fsteps_straight
      refine wp_ld_f64 ps.pY pb.yWs i.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
      fsteps_straight
      refine wp_loop_inv_same (ts := [i64, f64, f64])
        (fun (j, rLo, rHi, ()) => j.toNat ≤ P.p ∧
          f64IsFinite rLo = true ∧ f64IsFinite rHi = true ∧
          f64ValRat rLo ≤ P.y iFin - rangeSum 0 j.toNat (fun q => P.X iFin q * β q) ∧
          P.y iFin - rangeSum 0 j.toNat (fun q => P.X iFin q * β q) ≤ f64ValRat rHi ∧
          ∀ (loVal hiVal : RVec P.p)
            (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
            (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
            (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
            L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
            P.y iFin - rangeSum 0 j.toNat (fun q => P.X iFin q * β q) -
              (j.toNat : Rat) * (20 * u64 * Rg.M_r + 20 * eta64) ≤ f64ValRat rLo ∧
            f64ValRat rHi ≤
              P.y iFin - rangeSum 0 j.toNat (fun q => P.X iFin q * β q) +
              (j.toNat : Rat) * (20 * u64 * Rg.M_r + 20 * eta64))
        (fun (j, _, _, ()) => P.p - j.toNat)
        (fun J2a hJ2a => ?_) (fun J2a (j, rLo, rHi, ()) hinv2a ih2a => ?_)
      · fsteps_straight
        have hyF : f64IsFinite (pb.yWs[i.toNat]'(by omega)) = true := hyE ▸ (hyVal iFin).1
        have hyV : f64ValRat (pb.yWs[i.toNat]'(by omega)) = P.y iFin := hyE ▸ (hyVal iFin).2
        have hz0 : (0#64 : BitVec 64).toNat = 0 := rfl
        exact hJ2a (0#64, pb.yWs[i.toNat]'(by omega), pb.yWs[i.toNat]'(by omega), ())
          ⟨Nat.zero_le _, hyF, hyF,
            by rw [hyV, hz0, lpu_rangeSum_zero]; grind,
            by rw [hyV, hz0, lpu_rangeSum_zero]; grind,
            fun _ _ _ _ _ _ _ _ => by rw [hyV, hz0, lpu_rangeSum_zero]; simp; grind⟩
      · rcases hinv2a with ⟨hjLe, hrLoF, hrHiF, hrLoU, hrHiL, hrTight⟩
        fsteps_straight; fguard => hjLtBv hjGeBv
        · have hjLt : j.toNat < P.p := hPp ▸ hjLtBv
          have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
          let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
          have hbe : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
            getElem_eq_getD betaWs 0#64 (by omega) rfl
          have hbF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := hbe ▸ hBetaFin jFin
          fsteps_straight
          refine wp_ld_f64 betaPtr betaWs j.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
          c0_hstep; fsteps_straight
          have hJ2aStep : ∀ rLoN rHiN : BitVec 64,
              (f64IsFinite rLoN = true ∧ f64IsFinite rHiN = true ∧
              f64ValRat rLoN ≤ P.y iFin - rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) ∧
              P.y iFin - rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) ≤ f64ValRat rHiN ∧
              ∀ (loVal hiVal : RVec P.p)
                (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
                (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
                (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
                L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
                P.y iFin - rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) -
                  ((j.toNat + 1 : Nat) : Rat) * (20 * u64 * Rg.M_r + 20 * eta64) ≤ f64ValRat rLoN ∧
                f64ValRat rHiN ≤
                  P.y iFin - rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) +
                  ((j.toNat + 1 : Nat) : Rat) * (20 * u64 * Rg.M_r + 20 * eta64)) →
              J (rLoN, rHiN, ()) mem := fun rLoN rHiN ⟨h1, h2, h3, h4, h5⟩ => by
            apply hJ (rLoN, rHiN, ()) mem; apply wp_blocks_get_here; fsteps_straight
            exact ih2a (j + 1, rLoN, rHiN, ()) (by dsimp only; rw [hj1]; omega)
              (by dsimp only; rw [hj1]; exact ⟨by omega, h1, h2, h3, h4, h5⟩)
          fguard => hbNeCmp hbEqCmp
          · have ⟨hidx, hidxLt⟩ := bv64_mul_add_col hPn hjLt hiLt hPnMax hPpMax
            have hltIdx : j.toNat * P.n + i.toNat < pb.xWs.length := by omega
            have haddrX : ps.pX + (j * ps.n + i) * 8#64 =
                ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + i.toNat)) := by
              rw [bv64_addr_idx, hidx]
            fsteps_straight
            refine wp_ld_i64 probPtr _ 3 (fperm% hmU) rfl (list_lt 13 rfl (by decide)) ?_
            fsteps_straight
            refine wp_ld_f64 ps.pX pb.xWs (j.toNat * P.n + i.toNat) (fperm% hmU) haddrX hltIdx ?_
            fsteps_straight
            rename_i hrP; c0_hcall hDn; dsimp only [f64NextDnSpec]; fsteps_straight
            c0_hcall hUp; dsimp only [f64NextUpSpec]; fsteps_straight
            rename_i hrRLo; c0_hcall hDn; dsimp only [f64NextDnSpec]; fsteps_straight
            rename_i hrRHi; c0_hcall hUp; dsimp only [f64NextUpSpec]
            c0_hstep; fsteps_straight
            have hxE : pb.xWs[j.toNat * P.n + i.toNat]'hltIdx =
                pb.xWs.getD (j.toNat * P.n + i.toNat) 0#64 :=
              getElem_eq_getD pb.xWs 0#64 hltIdx rfl
            have hxF : f64IsFinite (pb.xWs[j.toNat * P.n + i.toNat]'hltIdx) = true :=
              hxE ▸ (hxVal iFin jFin).1
            have hxV : f64ValRat (pb.xWs[j.toNat * P.n + i.toNat]'hltIdx) = P.X iFin jFin :=
              hxE ▸ (hxVal iFin jFin).2
            have hbV : f64ValRat (betaWs[j.toNat]'(by omega)) = β jFin := hbe ▸ rfl
            have hstep := rangeSum_step (Nat.zero_le _) hjLt (fun q => P.X iFin q * β q)
            have hRegStep : ∀ (loVal hiVal : RVec P.p)
                (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
                (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
                (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
                L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
                f64IsFinite (ivNextDn _) = true ∧ f64IsFinite (ivNextUp _) = true ∧
                f64IsFinite (ivNextDn _) = true ∧ f64IsFinite (ivNextUp _) = true ∧
                P.y iFin - rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) -
                  ((j.toNat + 1 : Nat) : Rat) * (20 * u64 * Rg.M_r + 20 * eta64) ≤
                  f64ValRat (ivNextDn _) ∧
                f64ValRat (ivNextUp _) ≤
                  P.y iFin - rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) +
                  ((j.toNat + 1 : Nat) : Rat) * (20 * u64 * Rg.M_r + 20 * eta64) :=
              fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg => by
                have hBds := l0_regime_pow2_bounds Rg hL0Val.2.2.1
                have ⟨hTLo, hTHi⟩ := hrTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
                have hSubEq : P.y iFin - rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) =
                    (P.y iFin - rangeSum 0 j.toNat (fun q => P.X iFin q * β q)) -
                    f64ValRat (pb.xWs[j.toNat * P.n + i.toNat]'hltIdx) *
                    f64ValRat (betaWs[j.toNat]'(by omega)) := by rw [hstep, hxV, hbV]; grind
                have hStepT := iv_signed_sub_pair_step hrLoF hrHiF hxF hbF hrP hrRLo hrRHi
                  hjLt P.hp.2 Rg.M_r_nonneg (Rat.le_trans hBds.1 (pow2Z_le_of_le (by decide)))
                  (by rw [hxV, hbV]; exact leaf_primal_prod_abs (R := Rg) hBoxFeas iFin jFin)
                  (by rw [← hSubEq]
                      exact leaf_primal_res_partial_abs (R := Rg) hBoxFeas iFin (j.toNat + 1) hjLt)
                  hTLo hrLoU hrHiL hTHi
                rw [hSubEq]
                exact ⟨hStepT.1, hStepT.2.1, hStepT.2.2.1, hStepT.2.2.2.1,
                  hStepT.2.2.2.2.1, hStepT.2.2.2.2.2.2.2⟩
            have hErrGoal : ¬(f64IsFinite (ivNextDn _) = true ∧ f64IsFinite (ivNextUp _) = true ∧
                f64IsFinite (ivNextDn _) = true ∧ f64IsFinite (ivNextUp _) = true) →
                J () mem := fun hBad => by
              apply hJ () mem; apply wp_blocks_get_here; fsteps_straight
              refine lpu_step_err hmExp rfl rfl rfl fun m' hm' =>
                hRetErr bwenErrPrimalNonfin m' hm' ?_
              rintro ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, _, _⟩
              have hS := hRegStep loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
              exact hBad ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1⟩
            fguard => hcpLo hcpLoBad
            · fsteps_straight; fguard => hcpHi hcpHiBad
              · fsteps_straight; fguard => hcrLo hcrLoBad
                · fsteps_straight; fguard => hcrHi hcrHiBad
                  · have hpLoF := (f64IsFinite_iff_expMask _).mpr hcpLo
                    have hpHiF := (f64IsFinite_iff_expMask _).mpr hcpHi
                    have hrLoNF := (f64IsFinite_iff_expMask _).mpr hcrLo
                    have hrHiNF := (f64IsFinite_iff_expMask _).mpr hcrHi
                    have hpLoLe := sound_nextDn_fmul hxF hbF hrP hpLoF
                    have hpHiGe := sound_nextUp_fmul hxF hbF hrP hpHiF
                    have hrLoNLe := sound_nextDn_fsub hrLoF hpHiF hrRLo hrLoNF
                    have hrHiNGe := sound_nextUp_fsub hrHiF hpLoF hrRHi hrHiNF
                    exact hJ2aStep _ _ ⟨hrLoNF, hrHiNF,
                      by rw [hstep, ← hxV, ← hbV]; grind,
                      by rw [hstep, ← hxV, ← hbV]; grind,
                      fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg =>
                        (hRegStep loVal hiVal hlo hhi hcurv Rg M_lam0 hReg).2.2.2.2⟩
                  · exact hErrGoal fun h => ((f64IsFinite_iff_expMask _).mp h.2.2.2) hcrHiBad
                · exact hErrGoal fun h => ((f64IsFinite_iff_expMask _).mp h.2.2.1) hcrLoBad
              · exact hErrGoal fun h => ((f64IsFinite_iff_expMask _).mp h.2.1) hcpHiBad
            · exact hErrGoal fun h => ((f64IsFinite_iff_expMask _).mp h.1) hcpLoBad
          · have hb0 : β jFin = 0 := Classical.byContradiction fun hnz =>
              Bool.noConfusion (((fcmpLeaf_ne_zero_iff hbF).mpr
                (by dsimp only [β] at hnz; rwa [hbe])).symm.trans hbEqCmp)
            have hstep : rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) =
                rangeSum 0 j.toNat (fun q => P.X iFin q * β q) := by
              rw [rangeSum_step (Nat.zero_le _) hjLt (fun q => P.X iFin q * β q), hb0]; grind
            refine hJ2aStep rLo rHi ⟨hrLoF, hrHiF, by rw [hstep]; exact hrLoU,
              by rw [hstep]; exact hrHiL, fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg => ?_⟩
            have ⟨hTLo, hTHi⟩ := hrTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
            have hle := lpu_res_zero_step_tight (j := j.toNat) Rg.M_r_nonneg
            rw [hstep]; exact ⟨by grind, by grind⟩
        · have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGeBv)
          rw [hjEq, lpu_res_row_eq] at hrLoU hrHiL
          fsteps_straight; c0_hstep; fsteps_straight
          have hAbsJoin : ∀ (rAbs : BitVec 64),
              rAbs = (let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
                      let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
                      if fcmpLeaf .gt .d aLo aHi then aLo else aHi) →
              J (rAbs, ()) mem := fun rAbs hrAbsEq => by
            subst hrAbsEq
            apply hJ (_, ()) mem; apply wp_blocks_get_here; fsteps_straight
            rename_i hrR2; c0_hcall hUp; dsimp only [f64NextUpSpec]; fsteps_straight
            rename_i hrFit; c0_hcall hUp; dsimp only [f64NextUpSpec]
            c0_hstep; fsteps_straight
            have hErr2 : ¬(f64IsFinite (ivNextUp _) = true ∧ f64IsFinite (ivNextUp _) = true) →
                J () mem := fun hBad => by
              apply hJ () mem; apply wp_blocks_get_here; fsteps_straight
              refine lpu_step_err hmExp rfl rfl rfl fun m' hm' =>
                hRetErr bwenErrPrimalNonfin m' hm' ?_
              rintro ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, _, _⟩
              have ⟨hTLo, hTHi⟩ := hrTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
              rw [hjEq, lpu_res_row_eq] at hTLo hTHi
              have hRowT := leaf_primal_fit_row_step hL0Val hReg hBoxFeas iFin hfitF
                hrLoF hrHiF hTLo hrLoU hrHiL hTHi hrR2 hrFit hfitL
                (hfitU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg)
              exact hBad ⟨hRowT.1, hRowT.2.1⟩
            fguard => hcr2 hcr2Bad
            · fsteps_straight; fguard => hcFit hcFitBad
              · fsteps_straight
                have hr2F := (f64IsFinite_iff_expMask _).mpr hcr2
                have hfitNF := (f64IsFinite_iff_expMask _).mpr hcFit
                have hRowSound :=
                  lpu_fit_row_sound hrLoF hrHiF hfitF hrLoU hrHiL hrR2 hrFit hr2F hfitNF
                have hstep := rangeSum_step (Nat.zero_le _) hiLt (fun k => ratSq (P.res β k))
                exact ih2 (j, ivNextUp _, i + 1, ()) (by dsimp only; rw [hi1]; omega)
                  ⟨by rw [hi1]; omega, hfitNF, by rw [hi1, hstep]; grind,
                    fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg => by
                      have ⟨hTLo, hTHi⟩ := hrTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
                      rw [hjEq, lpu_res_row_eq] at hTLo hTHi
                      rw [hi1]
                      exact (leaf_primal_fit_row_step hL0Val hReg hBoxFeas iFin hfitF
                        hrLoF hrHiF hTLo hrLoU hrHiL hTHi hrR2 hrFit hfitL
                        (hfitU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg)).2.2.2⟩
              · exact hErr2 fun h => ((f64IsFinite_iff_expMask _).mp h.2) hcFitBad
            · exact hErr2 fun h => ((f64IsFinite_iff_expMask _).mp h.1) hcr2Bad
          fguard => hgtT hgtF
          · exact hAbsJoin (rLo &&& 0x7FFFFFFFFFFFFFFF#64) (by dsimp only; rw [ite_eq_left hgtT])
          · exact hAbsJoin (rHi &&& 0x7FFFFFFFFFFFFFFF#64)
              (by dsimp only; rw [ite_eq_right (by rw [hgtF]; decide)])
    · have hiEq : i.toNat = P.n := Nat.le_antisymm hiLe (hPn ▸ hiGeBv)
      fsteps_straight; rename_i hHalfRel; c0_hcall hUp; dsimp only [f64NextUpSpec]; fsteps_straight
      fguard => hHalfFinm hHalfInfm
      · rw [hiEq, lpu_rangeSum_full] at hfitL
        have hHalfF := (f64IsFinite_iff_expMask _).mpr hHalfFinm
        exact lpu_pen_loop_wp hUp rfl hVal hL0Val hlamLen hbetaLen hlamVal hBetaFin hBoxFeas
          hfitF rfl hHalfF hHalfRel hfitL
          (fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg => by
            have hU := hfitU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
            rw [hiEq, lpu_rangeSum_full] at hU; unfold normSq; dsimp only [β] at hU ⊢; grind)
          hmExp hRetErr hRetOk
      · fsteps_straight
        refine lpu_step_err hmExp rfl rfl rfl fun m' hm' => hRetErr bwenErrPrimalNonfin m' hm' ?_
        rintro ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, _, _⟩
        rw [hiEq, lpu_rangeSum_full] at hfitL
        have hFitU := hfitU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
        rw [hiEq, lpu_rangeSum_full] at hFitU
        exact ((f64IsFinite_iff_expMask _).mp
          (lpu_half_fit_finite hL0Val hReg hBoxFeas hfitF hHalfRel hfitL hFitU)) hHalfInfm

/-! ## 5. Phase 1 & Entry: `bwen_l0_vsolv_leaf_primal_upper_wp` -/

public theorem bwen_l0_vsolv_leaf_primal_upper_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, bwenL0VsolvLeafPrimalUpperSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_leaf_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, betaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, betaWs, out0, R, hm, hVal, hL0Val,
      hlamLen, hbetaLen, hlamVal, hQ⟩
  unfold Func.wp bwen_l0_vsolv_leaf_primal_upper_body
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hloLen : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiLen : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoordVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  obtain ⟨Rrest, hMemEq⟩ := lpu_mem_equiv probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs R
  have hmSaved : LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs out0 Rrest mem :=
    (hMemEq out0 mem).mp hm
  have hRetErr : ∀ (e : BitVec 64) (m' : Mem 64),
      LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs
        { out0 with P_hi := ivPInfBits, errCode := e } Rrest m' →
      ¬LpuReg P lam0 betaWs → Q (false, ()) m' := fun e m' hm' hno =>
    hQ false { out0 with P_hi := ivPInfBits, errCode := e } m' ((hMemEq _ m').mpr hm')
      (fun h => nomatch h)
      (fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hbf hbox =>
        False.elim (hno ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, hbf, hbox⟩))
  have hRetOk : ∀ (pHi : BitVec 64) (m' : Mem 64),
      LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs
        { out0 with P_hi := pHi } Rrest m' →
      f64IsFinite pHi = true →
      unifiedL0Obj P lam0 β ≤ f64ValRat pHi →
      (∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        f64ValRat pHi ≤ unifiedL0Obj P lam0 β + l0LeafPrimalFpErr Rg M_lam0) →
      (∀ k : Fin P.p, f64IsFinite (betaWs.getD k.val 0#64) = true) →
      P.BoxFeas β → Q (true, ()) m' :=
    fun pHi m' hm' hpF hObj hTight hbf hbox =>
      hQ true { out0 with P_hi := pHi } m' ((hMemEq _ m').mpr hm')
        (fun _ => ⟨hpF, hbf, hbox, hObj⟩)
        (fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg _ _ =>
          ⟨rfl, hTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg⟩)
  clear hm
  have hmU := hmSaved; unfold LpuExpMem at hmU
  fsteps_straight
  refine wp_ld_i64 probPtr _ 0 (fperm% hmU) (bv64_addr_zero _) (list_lt 13 rfl (by decide)) ?_
  fsteps_straight
  refine wp_ld_i64 probPtr _ 1 (fperm% hmU) rfl (list_lt 13 rfl (by decide)) ?_; fsteps_straight
  refine wp_loop_inv_same (ts := [i64])
    (fun (j, ()) => j.toNat ≤ P.p ∧
      ∀ k : Fin P.p, k.val < j.toNat →
        f64IsFinite (betaWs.getD k.val 0#64) = true ∧ loSat (P.lo k) (β k) ∧ hiSat (P.hi k) (β k))
    (fun (j, ()) => P.p - j.toNat)
    (fun J1 hJ1 => ?_) (fun J1 (j, ()) hinv1 ih1 => ?_)
  · fsteps_straight
    exact hJ1 (0#64, ()) ⟨Nat.zero_le _, fun _ h => by simp at h⟩
  · rcases hinv1 with ⟨hjLe, hboxSoFar⟩
    fsteps_straight; fguard => hjLtBv hjGeBv
    · have hjLt : j.toNat < P.p := hPp ▸ hjLtBv
      have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
      let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
      have hbe : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
        getElem_eq_getD betaWs 0#64 (by omega) rfl
      have hloE : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
        getElem_eq_getD pb.loWs 0#64 (by omega) rfl
      have hhiE : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
        getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
      fsteps_straight
      refine wp_ld_f64 betaPtr betaWs j.toNat (fperm% hmU) (bv64_addr_idx betaPtr j) (by omega) ?_
      c0_hstep; fsteps_straight
      have hErrGoal : ¬LpuReg P lam0 betaWs → J () mem := fun hno => by
        apply hJ () mem; apply wp_blocks_get_here; fsteps_straight
        exact lpu_step_err hmSaved rfl rfl rfl fun m' hm' => hRetErr bwenErrPrimalInfeas m' hm' hno
      fguard => hbjFin hbjInf
      · fsteps_straight
        refine wp_ld_i64 probPtr _ 8 (fperm% hmU) rfl (list_lt 13 rfl (by decide)) ?_
        fsteps_straight
        refine wp_ld_f64 ps.pLo pb.loWs j.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
        fsteps_straight
        fguard => hloOk hloBad
        · fsteps_straight
          refine wp_ld_i64 probPtr _ 9 (fperm% hmU) rfl (list_lt 13 rfl (by decide)) ?_
          fsteps_straight
          refine wp_ld_f64 ps.pHi pb.hiWs j.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
          fsteps_straight
          fguard => hhiOk hhiBad
          · fsteps_straight
            refine ih1 (j + 1, ()) (by dsimp only; rw [hj1]; omega)
              ⟨by rw [hj1]; omega, fun k hk => ?_⟩
            rw [hj1] at hk
            by_cases hkj : k.val = j.toNat
            · have hbe' : betaWs[j.toNat]'(by omega) = betaWs.getD k.val 0#64 :=
                getElem_eq_getD betaWs 0#64 (by omega) hkj.symm
              have hloE' : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD k.val 0#64 :=
                getElem_eq_getD pb.loWs 0#64 (by omega) hkj.symm
              have hhiE' : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD k.val 0#64 :=
                getElem_eq_getD pb.hiWs 0#64 (by omega) hkj.symm
              have hbf : f64IsFinite (betaWs.getD k.val 0#64) = true :=
                hbe' ▸ (f64IsFinite_iff_expMask _).mpr hbjFin
              rw [hloE', hbe'] at hloOk; rw [hhiE', hbe'] at hhiOk
              exact ⟨hbf, loSat_of_fcmpLe (hCoordVal k).2.2.2.2.2.2.1 hbf hloOk,
                hiSat_of_fcmpLe (hCoordVal k).2.2.2.2.2.2.2 hbf hhiOk⟩
            · exact hboxSoFar k (by omega)
          · refine hErrGoal fun ⟨_, _, _, _, _, _, _, _, hbf, hbox⟩ => ?_
            have hle := fcmpLe_of_hiSat (hCoordVal jFin).2.2.2.2.2.2.2 (hbf jFin) (hbox jFin).2
            rw [← hbe, ← hhiE] at hle; exact Bool.noConfusion (hle.symm.trans hhiBad)
        · refine hErrGoal fun ⟨_, _, _, _, _, _, _, _, hbf, hbox⟩ => ?_
          have hle := fcmpLe_of_loSat (hCoordVal jFin).2.2.2.2.2.2.1 (hbf jFin) (hbox jFin).1
          rw [← hbe, ← hloE] at hle; exact Bool.noConfusion (hle.symm.trans hloBad)
      · refine hErrGoal fun ⟨_, _, _, _, _, _, _, _, hbf, _⟩ => ?_
        have hfin := (f64IsFinite_iff_expMask _).mp (hbf jFin)
        rw [← hbe] at hfin; exact hfin hbjInf
    · have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGeBv)
      have hBetaFin : ∀ k : Fin P.p, f64IsFinite (betaWs.getD k.val 0#64) = true :=
        fun k => (hboxSoFar k (by omega)).1
      have hBoxFeas : P.BoxFeas β :=
        fun k => ⟨(hboxSoFar k (by omega)).2.1, (hboxSoFar k (by omega)).2.2⟩
      exact lpu_fit_loop_wp hUp hDn rfl rfl hVal hL0Val hlamLen hbetaLen hlamVal
        hBetaFin hBoxFeas hmSaved hRetErr
        (fun pHi m' hm' hpF hObj hTight => hRetOk pHi m' hm' hpF hObj hTight hBetaFin hBoxFeas)

#assert_std3 bwen_l0_vsolv_leaf_primal_upper_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalWp
