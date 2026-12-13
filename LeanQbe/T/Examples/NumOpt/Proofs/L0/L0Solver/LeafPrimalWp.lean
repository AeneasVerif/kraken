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
    have hloV : f64ValRat aLo = (f64ValRat rLo).abs := f64ValRat_fabs rLo
    have hhiV : f64ValRat aHi = (f64ValRat rHi).abs := f64ValRat_fabs rHi
    dsimp only [rAbs]; split
    · rename_i hgt
      have hge := (fcmpLeaf_eq_rat_gt haLoF haHiF).mp hgt
      rw [hloV, hhiV] at hge
      rw [hloV, rat_abs_eq resVal, rat_abs_eq (f64ValRat rLo), rat_abs_eq (f64ValRat rHi)] at *
      split <;> split at hge <;> split at hge <;> grind
    · rename_i hngt
      have hle : f64ValRat aLo ≤ f64ValRat aHi := Classical.byContradiction fun hlt => by
        have htrue := (fcmpLeaf_eq_rat_gt haLoF haHiF).mpr (by grind)
        exact hngt htrue
      rw [hloV, hhiV] at hle
      rw [hhiV, rat_abs_eq resVal, rat_abs_eq (f64ValRat rLo), rat_abs_eq (f64ValRat rHi)] at *
      split <;> split at hle <;> split at hle <;> grind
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
  have h1qF := f64IsFinite_operands_of_nextUp_add hPen2 hp2F
    (unpack_ne_ninf_ivNextUp _) (unpack_ne_ninf_ivNextUp _)
  have hp1F := h1qF.1; have hqF := h1qF.2
  have hl1F : f64IsFinite (ivNextUp rL1) = true :=
    (f64IsFinite_operands_of_nextUp_add hPen1 hp1F (unpack_ne_ninf_of_finite hpenF)
      (unpack_ne_ninf_ivNextUp _)).2
  have hrb2F : f64IsFinite (ivNextUp rRb2) = true :=
    f64IsFinite_rhs_of_nextUp_nonneg_mul LeafPrimalBound.f64IsFinite_half
      (by rw [f64ValRat_half]; grind) hQ hqF (unpack_ne_ninf_ivNextUp _)
  have hb2F : f64IsFinite (ivNextUp rB2) = true :=
    f64IsFinite_rhs_of_nextUp_nonneg_mul hrhoF (hrhoEq ▸ P.hrho j)
      hRb2 hrb2F (unpack_ne_ninf_ivNextUp _)
  let abW := if 0 < f64ValRat bjW then bjW else bjW ^^^ 0x8000000000000000#64
  have habF : f64IsFinite abW = true := by
    dsimp only [abW]; split
    · exact hbjF
    · rw [f64IsFinite_fneg]; exact hbjF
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

private theorem lpu_half_fit_finite {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (_hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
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
  have hBds := l0_regime_pow2_bounds R hL0.2.2.1
  have hMr413 : R.M_r ≤ pow2Z 413 := hBds.1
  have hpLe4096 : (P.p : Rat) ≤ pow2Z 12 := by
    rw [pow2Z_12_eq]; exact Rat.natCast_le_natCast.mpr hL0.2.2.1
  have hnLe20 : (P.n : Rat) ≤ pow2Z 20 := by
    rw [pow2Z_20_eq]; exact Rat.natCast_le_natCast.mpr R.hDims.2.1
  let Δr := l0LeafPrimalResErr R
  let r2Max := ratSq (R.M_r + Δr)
  let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
  have hΔrNN : 0 ≤ Δr := by
    dsimp only [Δr, l0LeafPrimalResErr]
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) R.M_r_nonneg
    have := eta64_pos; exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)
  have hMrΔ414 : R.M_r + Δr ≤ pow2Z 414 := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt u64_pos) h20 u64_le_pow2Z
      (c := -48) (by omega)
    have h2 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hpLe4096 h1
      (c := -36) (by omega)
    have h3 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos) h20
      eta64_le_pow2Z (c := -1070) (by omega)
    have h4 := pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hpLe4096 h3
      (c := -1057) (by omega)
    have h2' : (P.p : Rat) * (20 * u64) ≤ 1 / 16 :=
      Rat.le_trans h2 (by rw [← pow2Z_neg4_eq]; exact pow2Z_le_of_le (by omega))
    have hm := Rat.mul_le_mul_of_nonneg_right h2' R.M_r_nonneg
    have he : pow2Z (-1057) ≤ (1 / 2) * pow2Z 413 := by
      have ha := pow2Z_le_of_le (show (-1057 : Int) ≤ 412 by omega)
      have hb : pow2Z 413 = 2 * pow2Z 412 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have h414 : pow2Z 414 = 2 * pow2Z 413 := by rw [← pow2Z_add_one]; rfl
    have := R.M_r_nonneg; have := pow2Z_pos 413
    dsimp only [Δr, l0LeafPrimalResErr]; rw [h414]; grind
  have hr2Max828 : r2Max ≤ pow2Z 828 :=
    pow2Z_mul_le (by have := R.M_r_nonneg; grind) (by have := R.M_r_nonneg; grind)
      hMrΔ414 hMrΔ414 (c := 828) (by omega)
  have hNormSqLe : normSq (P.res β) ≤ (P.n : Rat) * r2Max := by
    have h1 : normSq (P.res β) ≤ finSum (fun _ : Fin P.n => r2Max) := by
      unfold normSq
      refine finSum_le fun i => ?_
      have h := leaf_primal_res_partial_abs (R := R) hβ i P.p (Nat.le_refl P.p)
      rw [lpu_res_row_eq] at h
      rw [show ratSq (P.res β i) = ratSq (P.res β i).abs by
        unfold ratSq; rw [rat_abs_eq]; split <;> grind]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (by grind) (by grind)
    rw [finSum_const] at h1; exact h1
  have hnr : (P.n : Rat) * r2Max ≤ pow2Z 848 :=
    pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg _) hnLe20 hr2Max828 (c := 848) (by omega)
  have hfr829 : fitRowErr ≤ pow2Z 829 := by
    have h1 : 2 * R.M_r * Δr + ratSq Δr ≤ r2Max := by
      have := ratSq_nonneg R.M_r; unfold r2Max ratSq at *; grind
    have h2 : 4 * u64 * r2Max ≤ (1 / 2) * pow2Z 828 := by
      have h4uH : 4 * u64 ≤ 1 / 2 := by
        rw [four_u64_eq, ← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
      have := Rat.mul_le_mul_of_nonneg_right h4uH (ratSq_nonneg (R.M_r + Δr))
      dsimp only [r2Max] at hr2Max828 ⊢; grind
    have h3 : 4 * eta64 ≤ (1 / 2) * pow2Z 828 := by
      rw [four_eta64_eq]
      have ha := pow2Z_le_of_le (show (-1073 : Int) ≤ 827 by omega)
      have hb : pow2Z 828 = 2 * pow2Z 827 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have h829 : pow2Z 829 = 2 * pow2Z 828 := by rw [← pow2Z_add_one]; rfl
    dsimp only [fitRowErr]; rw [h829]; grind
  have hfs850 : f64ValRat fitHi ≤ pow2Z 851 := by
    have h8u : 8 * u64 ≤ pow2Z (-50) := by
      have := four_u64_eq; have : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
      grind
    have h8e : 8 * eta64 ≤ pow2Z (-1072) := by
      have := four_eta64_eq
      have : pow2Z (-1072) = 2 * pow2Z (-1073) := by rw [← pow2Z_add_one]; rfl
      grind
    have ha := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 8 * u64)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg (R.M_r + Δr))) h8u hnr
      (c := 798) (by omega)
    have hb := pow2Z_sum_le ha h8e (k := 798) (c := 799) (by omega) (by omega) (by omega)
    have htot := pow2Z_sum_le hfr829 hb (k := 829) (c := 830) (by omega) (by omega) (by omega)
    have hnn : 0 ≤ fitRowErr + (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64) := by
      dsimp only [fitRowErr]
      have := Rat.mul_nonneg (by have := R.M_r_nonneg; grind : 0 ≤ 2 * R.M_r) hΔrNN
      have := ratSq_nonneg Δr
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) (ratSq_nonneg (R.M_r + Δr))
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg (R.M_r + Δr)))
      have := eta64_pos; dsimp only [r2Max]; grind
    have hc := pow2Z_mul_le Rat.natCast_nonneg hnn hnLe20 htot (c := 850) (by omega)
    have h851 := pow2Z_sum_le hnr hc (k := 850) (c := 851) (by omega) (by omega) (by omega)
    grind
  have hFitNN : 0 ≤ f64ValRat fitHi := Rat.le_trans (normSq_nonneg _) hFitL
  have hHalfNN : 0 ≤ f64ValRat 0x3FE0000000000000#64 * f64ValRat fitHi := by
    rw [f64ValRat_half]; grind
  have hHalfBd : (f64ValRat 0x3FE0000000000000#64 * f64ValRat fitHi).abs ≤ pow2Z 851 := by
    rw [rat_abs_eq, ite_eq_left hHalfNN, f64ValRat_half]
    have := pow2Z_pos 851; grind
  exact (ivNextUp_fmul_tight LeafPrimalBound.f64IsFinite_half hfitF hHalf
    (Rat.le_trans hHalfBd (pow2Z_le_of_le (by omega)))).1

private def LpuReg (P : UnifiedProb) (lam0 : RVec P.p) (betaWs : List (BitVec 64)) : Prop :=
  ∃ (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64))

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) for `leaf_primal_upper` -/

private c0_subexpr! lpuFitSub from bwen_l0_vsolv_leaf_primal_upper_body at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! lpuPenSub from lpuFitSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_call "f64_next_up", callSkip 1, to_jnz 1, jnzT]

/-! ## 3. Phase 3: Penalty Loop & Final `P_hi` (`lpu_pen_loop_wp`) -/

set_option maxHeartbeats 600000 in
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
      L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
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
        L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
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
  unfold LpuExpMem at hmExp
  unfold lpuPenSub
  refine wp_loop_inv_same (ts := [i64, f64])
    (fun (j, penHi, ()) => j.toNat ≤ P.p ∧ f64IsFinite penHi = true ∧
      rangeSum 0 j.toNat (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
        f64ValRat penHi ∧
      ∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        let M_pen1 := l0LeafCoordPenMax Rg M_lam0
        let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * Rg.M_ρ) * eta64
        let penStepErr := penCoordErr + 16 * u64 * ((P.p : Rat) * M_pen1) + 16 * eta64
        f64ValRat penHi ≤
          rangeSum 0 j.toNat (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
          (j.toNat : Rat) * penStepErr)
    (fun (j, _, ()) => P.p - j.toNat)
    (fun J3 hJ3 => ?_) (fun J3 (j, penHi, ()) hinv3 ih3 => ?_)
  · sym =>
      fsteps
      tactic =>
        have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        have h0n : ((0 : BitVec 64)).toNat = 0 := rfl
        refine ⟨Nat.zero_le _, f64IsFinite_zero,
          by rw [hz0, h0n, lpu_rangeSum_zero]; exact Rat.le_refl,
          fun _ _ _ _ _ _ _ _ => ?_⟩
        rw [hz0, h0n, lpu_rangeSum_zero]; simp; grind
  · rcases hinv3 with ⟨hjLe, hpenF, hpenL, hpenU⟩
    sym =>
      fsteps_nogrp
      · -- `j < p`: step into `if (bj != 0.0)` join
        fstep
        ftactic =>
          have hjLt : j.toNat < P.p := by omega
          have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
          let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
          have hbe : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
            getElem_eq_getD betaWs 0#64 (by omega) rfl
          have hJ3Step : ∀ penN : BitVec 64,
              ((f64IsFinite penN = true →
                rangeSum 0 (j.toNat + 1)
                  (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
                  f64ValRat penN) ∧
              (∀ (loVal hiVal : RVec P.p)
                (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
                (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
                (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
                L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
                let M_pen1 := l0LeafCoordPenMax Rg M_lam0
                let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * Rg.M_ρ) * eta64
                let penStepErr := penCoordErr + 16 * u64 * ((P.p : Rat) * M_pen1) + 16 * eta64
                f64IsFinite penN = true ∧
                f64ValRat penN ≤
                  rangeSum 0 (j.toNat + 1)
                    (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
                  ((j.toNat + 1 : Nat) : Rat) * penStepErr)) →
              J (penN, ()) mem := fun penN ⟨hS, hT⟩ => by
            apply hJ (penN, ()) mem
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1]; omega
              · tactic =>
                  have hNF : f64IsFinite penN = true :=
                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                  rw [hj1]
                  exact ⟨by omega, hNF, hS hNF,
                    fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg =>
                      (hT loVal hiVal hlo hhi hcurv Rg M_lam0 hReg).2⟩
              · tactic =>
                  apply hRetErr bwenErrPrimalNonfin
                  · unfold LpuExpMem ivPInfBits bwenErrPrimalNonfin; framecalc
                  · rintro ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, _, _⟩
                    have hNF := (hT loVal hiVal hlo hhi hcurv Rg M_lam0 hReg).1
                    exact ((f64IsFinite_iff_expMask _).mp hNF) (by assumption)
          clear hJ
          sym =>
            fsteps_nogrp
            · -- `bj != 0.0`
              fstep
              ftactic =>
                have hbF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := by
                  rw [hbe]; exact hBetaFin jFin
                have hbNe : β jFin ≠ 0 := by
                  have hne : fcmpLeaf .ne .d (betaWs[j.toNat]'(by omega)) 0#64 = true :=
                    by assumption
                  dsimp only [β]; rw [← hbe]; exact (fcmpLeaf_ne_zero_iff hbF).mp hne
                have hrhoE : pb.rhoWs[j.toNat]'(by omega) = pb.rhoWs.getD j.toNat 0#64 :=
                  getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl
                have hl0E : lam0Ws[j.toNat]'(by omega) = lam0Ws.getD j.toNat 0#64 :=
                  getElem_eq_getD lam0Ws 0#64 (by omega) rfl
                have hlpE : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD j.toNat 0#64 :=
                  getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
                have hlnE : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD j.toNat 0#64 :=
                  getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
                have hrhoF : f64IsFinite (pb.rhoWs[j.toNat]'(by omega)) = true := by
                  rw [hrhoE]; exact (hCoordVal jFin).2.2.2.2.1
                have hrhoV : f64ValRat (pb.rhoWs[j.toNat]'(by omega)) = P.rho jFin := by
                  rw [hrhoE]; exact (hCoordVal jFin).2.2.2.2.2.1
                have hl0F : f64IsFinite (lam0Ws[j.toNat]'(by omega)) = true := by
                  rw [hl0E]; exact (hlamVal jFin).1
                have hl0V : f64ValRat (lam0Ws[j.toNat]'(by omega)) = lam0 jFin := by
                  rw [hl0E]; exact (hlamVal jFin).2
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
                    J (pen1, ()) mem := fun pen1
                      ⟨lamW, rL1, rPen1, hpeq, hlamF, hlamEq, hL1, hP1⟩ => by
                  subst hpeq
                  apply hJ (ivNextUp rPen1, ()) mem
                  sym =>
                    fsteps_nogrp; fcall hUp; fsteps_nogrp; fcall hUp; fsteps_nogrp
                    fcall hUp; fsteps_nogrp; fcall hUp; fsteps_nogrp; fcall hUp; fsteps_nogrp
                    tactic =>
                      refine ⟨fun hp3F => ?_,
                        fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg => ?_⟩
                      · have hβj : β jFin = f64ValRat (betaWs[j.toNat]'(by omega)) := by
                          dsimp only [β, jFin]; rw [hbe]
                        have hS := lpu_pen_coord_sound (P := P) (lam0 := lam0) jFin hpenF
                          hbF hlamF (by rwa [← hβj])
                          hrhoF hrhoV hl0F hl0V (by rwa [← hβj])
                          hP1 (by assumption) (by assumption)
                          (by assumption) (by assumption) (by assumption) hp3F
                        have hstep := rangeSum_step (Nat.zero_le _) hjLt
                          (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q)
                        have hbNe' : β ⟨j.toNat, hjLt⟩ ≠ 0 := hbNe
                        rw [hstep]; simp only [hbNe', ↓reduceIte]
                        rw [hbe] at hS; dsimp only [β, jFin] at hS ⊢; grind
                      · have hT := leaf_primal_pen_coord_step hL0Val hReg hBoxFeas jFin hpenF
                          hbF (by rw [hbe]) hbNe hlamF hlamEq hrhoF hrhoV hl0F hl0V
                          hL1 hP1 (by assumption) (by assumption) (by assumption)
                          (by assumption) (by assumption) hpenL
                          (hpenU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg)
                        exact ⟨hT.1, hT.2.2⟩
                clear hJ
                sym =>
                  fsteps_nogrp
                  · -- `bj > 0.0`
                    fcall hUp; fsteps_nogrp; fcall hUp; fsteps_nogrp
                    tactic =>
                      have hpos : 0 < β jFin := by
                        have hgt : fcmpLeaf .gt .d (betaWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        dsimp only [β]; rw [← hbe]; exact (fcmpLeaf_gt_zero_iff hbF).mp hgt
                      have hlpF : f64IsFinite (pb.lpWs[j.toNat]'(by omega)) = true := by
                        rw [hlpE]; exact (hCoordVal jFin).1
                      have hlpV : f64ValRat (pb.lpWs[j.toNat]'(by omega)) = P.lamPos jFin := by
                        rw [hlpE]; exact (hCoordVal jFin).2.1
                      exact ⟨_, _, _, rfl, hlpF, by simp [hpos, hlpV],
                        by simp only [hpos, ↓reduceIte]; assumption, by assumption⟩
                  · -- `bj < 0.0`
                    fcall hUp; fsteps_nogrp; fcall hUp; fsteps_nogrp
                    tactic =>
                      have hnpos : ¬(0 < β jFin) := fun hp => by
                        have hgtF : fcmpLeaf .gt .d (betaWs[j.toNat]'(by omega)) 0#64 = false :=
                          by assumption
                        have htrue := (fcmpLeaf_gt_zero_iff hbF).mpr
                          (by dsimp only [β] at hp; rwa [hbe])
                        rw [htrue] at hgtF; cases hgtF
                      have hlnF : f64IsFinite (pb.lnWs[j.toNat]'(by omega)) = true := by
                        rw [hlnE]; exact (hCoordVal jFin).2.2.1
                      have hlnV : f64ValRat (pb.lnWs[j.toNat]'(by omega)) = P.lamNeg jFin := by
                        rw [hlnE]; exact (hCoordVal jFin).2.2.2.1
                      exact ⟨_, _, _, rfl, hlnF, by simp [hnpos, hlnV],
                        by simp only [hnpos, ↓reduceIte]; assumption, by assumption⟩
            · -- `bj == 0.0`
              tactic =>
                have hbF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := by
                  rw [hbe]; exact hBetaFin jFin
                have hb0 : β jFin = 0 := Classical.byContradiction fun hnz => by
                  have hneF : fcmpLeaf .ne .d (betaWs[j.toNat]'(by omega)) 0#64 = false :=
                    by assumption
                  have htrue := (fcmpLeaf_ne_zero_iff hbF).mpr
                    (by dsimp only [β] at hnz; rwa [hbe])
                  rw [htrue] at hneF; cases hneF
                have hstep :
                    rangeSum 0 (j.toNat + 1)
                      (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) =
                    rangeSum 0 j.toNat
                      (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) := by
                  rw [rangeSum_step (Nat.zero_le _) hjLt
                    (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q)]
                  have hb0' : β ⟨j.toNat, hjLt⟩ = 0 := hb0
                  simp only [hb0', unifiedL0_penCoord_zero, ↓reduceIte]; grind
                refine ⟨fun _ => by rw [hstep]; exact hpenL,
                  fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg => ?_⟩
                refine ⟨hpenF, ?_⟩
                have hU := hpenU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
                have hMpen1NN : 0 ≤ l0LeafCoordPenMax Rg M_lam0 := by
                  unfold l0LeafCoordPenMax
                  have := Rat.mul_nonneg Rg.hMlam Rg.hMβ
                  have := Rat.mul_nonneg Rg.hMρ (ratSq_nonneg Rg.M_β)
                  have := hReg.2.2.1; grind
                have hstepNN : 0 ≤ 32 * u64 * l0LeafCoordPenMax Rg M_lam0 +
                    (32 + 4 * Rg.M_ρ) * eta64 +
                    16 * u64 * ((P.p : Rat) * l0LeafCoordPenMax Rg M_lam0) + 16 * eta64 := by
                  have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64) hMpen1NN
                  have := Rat.mul_nonneg (by have := Rg.hMρ; grind : 0 ≤ 32 + 4 * Rg.M_ρ)
                    (Rat.le_of_lt eta64_pos)
                  have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 16 * u64)
                    (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hMpen1NN)
                  have := eta64_pos; grind
                have hcast : ((j.toNat + 1 : Nat) : Rat) = (j.toNat : Rat) + 1 := by
                  rw [Rat.natCast_add]; rfl
                rw [hstep]
                have hle : (j.toNat : Rat) * (32 * u64 * l0LeafCoordPenMax Rg M_lam0 +
                    (32 + 4 * Rg.M_ρ) * eta64 +
                    16 * u64 * ((P.p : Rat) * l0LeafCoordPenMax Rg M_lam0) + 16 * eta64) ≤
                    ((j.toNat + 1 : Nat) : Rat) * (32 * u64 * l0LeafCoordPenMax Rg M_lam0 +
                    (32 + 4 * Rg.M_ρ) * eta64 +
                    16 * u64 * ((P.p : Rat) * l0LeafCoordPenMax Rg M_lam0) + 16 * eta64) :=
                  Rat.mul_le_mul_of_nonneg_right (by rw [hcast]; grind) hstepNN
                exact Rat.le_trans hU (by grind)
      · -- Exit Loop 3 (`j = p`): `p_hi = f64_next_up(half_fit_hi + pen_hi)`
        fcall hUp
        fsteps_nogrp
        · -- Finite `p_hi` -> write `out->P_hi = p_hi`, return `true`
          tactic =>
            have hjEq : j.toNat = P.p := by omega
            rw [hjEq, lpu_rangeSum_full] at hpenL
            have hpHiF : f64IsFinite (ivNextUp _) = true :=
              (f64IsFinite_iff_expMask _).mpr (by assumption)
            have hpGe := sound_nextUp_fadd hHalfF hpenF (by assumption) hpHiF
            have hObjEq : unifiedL0Obj P lam0 β =
                (1 / 2) * normSq (P.res β) +
                finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) := by
              unfold unifiedL0Obj; congr 1; exact finSum_congr fun q => by grind
            apply hRetOk (ivNextUp _)
            · unfold LpuExpMem; framecalc
            · exact hpHiF
            · rw [hObjEq]; grind
            · intro loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
              have hPenU := hpenU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
              rw [hjEq, lpu_rangeSum_full] at hPenU
              have hFin := leaf_primal_final_step hL0Val hReg hBoxFeas hfitF hpenF
                hHalfRel (by assumption) hFitL (hFitU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg)
                hpenL hPenU
              exact hFin.2.2.2
        · -- Non-finite `p_hi` -> fail closed (impossible under regime!)
          tactic =>
            apply hRetErr bwenErrPrimalNonfin
            · unfold LpuExpMem ivPInfBits bwenErrPrimalNonfin; framecalc
            · rintro ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, _, _⟩
              have hjEq : j.toNat = P.p := by omega
              rw [hjEq, lpu_rangeSum_full] at hpenL
              have hPenU := hpenU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
              rw [hjEq, lpu_rangeSum_full] at hPenU
              have hFin := leaf_primal_final_step hL0Val hReg hBoxFeas hfitF hpenF
                hHalfRel (by assumption) hFitL (hFitU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg)
                hpenL hPenU
              exact ((f64IsFinite_iff_expMask _).mp hFin.2.1) (by assumption)

/-! ## 4. Phase 2: Residual Norm-Squared Loop & `half_fit_hi` (`lpu_fit_loop_wp`) -/

set_option maxHeartbeats 1200000 in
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
        L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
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
  have hmSaved := hmExp
  unfold LpuExpMem at hmExp
  unfold lpuFitSub
  refine wp_loop_inv_same (ts := [i64, f64, i64])
    (fun (_, fitHi, i, ()) => i.toNat ≤ P.n ∧ f64IsFinite fitHi = true ∧
      rangeSum 0 i.toNat (fun k => ratSq (P.res β k)) ≤ f64ValRat fitHi ∧
      ∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        let Δr := l0LeafPrimalResErr Rg
        let r2Max := ratSq (Rg.M_r + Δr)
        let fitRowErr := 2 * Rg.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
        f64ValRat fitHi ≤ rangeSum 0 i.toNat (fun k => ratSq (P.res β k)) +
          (i.toNat : Rat) *
            (fitRowErr + (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64)))
    (fun (_, _, i, ()) => P.n - i.toNat)
    (fun J2 hJ2 => ?_) (fun J2 (_, fitHi, i, ()) hinv2 ih2 => ?_)
  · sym =>
      fsteps
      tactic =>
        have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        have h0n : ((0 : BitVec 64)).toNat = 0 := rfl
        refine ⟨Nat.zero_le _, f64IsFinite_zero,
          by rw [hz0, h0n, lpu_rangeSum_zero]; exact Rat.le_refl,
          fun _ _ _ _ _ _ _ _ => ?_⟩
        rw [hz0, h0n, lpu_rangeSum_zero]; simp; grind
  · rcases hinv2 with ⟨hiLe, hfitF, hfitL, hfitU⟩
    sym =>
      fsteps_nogrp
      · -- `i < n`: inner loop `j = 0 .. p`
        ftactic =>
          have hiLt : i.toNat < P.n := by omega
          have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
          let iFin : Fin P.n := ⟨i.toNat, hiLt⟩
          have hyE : pb.yWs[i.toNat]'(by omega) = pb.yWs.getD i.toNat 0#64 :=
            getElem_eq_getD pb.yWs 0#64 (by omega) rfl
          refine wp_loop_inv_same (ts := [i64, f64, f64])
            (fun (j, rLo, rHi, ()) => j.toNat ≤ P.p ∧
              f64IsFinite rLo = true ∧ f64IsFinite rHi = true ∧
              f64ValRat rLo ≤ P.y iFin - rangeSum 0 j.toNat (fun q => P.X iFin q * β q) ∧
              P.y iFin - rangeSum 0 j.toNat (fun q => P.X iFin q * β q) ≤ f64ValRat rHi ∧
              ∀ (loVal hiVal : RVec P.p)
                (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
                (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
                (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
                L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
                P.y iFin - rangeSum 0 j.toNat (fun q => P.X iFin q * β q) -
                  (j.toNat : Rat) * (20 * u64 * Rg.M_r + 20 * eta64) ≤ f64ValRat rLo ∧
                f64ValRat rHi ≤
                  P.y iFin - rangeSum 0 j.toNat (fun q => P.X iFin q * β q) +
                  (j.toNat : Rat) * (20 * u64 * Rg.M_r + 20 * eta64))
            (fun (j, _, _, ()) => P.p - j.toNat)
            (fun J2a hJ2a => ?_) (fun J2a (j, rLo, rHi, ()) hinv2a ih2a => ?_)
          · sym =>
              fsteps
              tactic =>
                have hyF : f64IsFinite (pb.yWs[i.toNat]'(by omega)) = true := by
                  rw [hyE]; exact (hyVal iFin).1
                have hyV : f64ValRat (pb.yWs[i.toNat]'(by omega)) = P.y iFin := by
                  rw [hyE]; exact (hyVal iFin).2
                have hz0 : ((0 : BitVec 64)).toNat = 0 := rfl
                refine ⟨Nat.zero_le _, hyF, hyF,
                  by rw [hyV, hz0, lpu_rangeSum_zero]; grind,
                  by rw [hyV, hz0, lpu_rangeSum_zero]; grind,
                  fun _ _ _ _ _ _ _ _ => by rw [hyV, hz0, lpu_rangeSum_zero]; simp; grind⟩
          · rcases hinv2a with ⟨hjLe, hrLoF, hrHiF, hrLoU, hrHiL, hrTight⟩
            sym =>
              fsteps_nogrp
              · -- `j < p`: `if (bj != 0.0)`
                fstep
                ftactic =>
                  have hjLt : j.toNat < P.p := by omega
                  have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
                  let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
                  have hbe : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
                    getElem_eq_getD betaWs 0#64 (by omega) rfl
                  have hJ2aStep : ∀ rLoN rHiN : BitVec 64,
                      (f64IsFinite rLoN = true ∧ f64IsFinite rHiN = true ∧
                      f64ValRat rLoN ≤
                        P.y iFin - rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) ∧
                      P.y iFin - rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) ≤
                        f64ValRat rHiN ∧
                      ∀ (loVal hiVal : RVec P.p)
                        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
                        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
                        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
                        (M_lam0 : Rat),
                        L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
                        P.y iFin - rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) -
                          ((j.toNat + 1 : Nat) : Rat) *
                            (20 * u64 * Rg.M_r + 20 * eta64) ≤ f64ValRat rLoN ∧
                        f64ValRat rHiN ≤
                          P.y iFin - rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) +
                          ((j.toNat + 1 : Nat) : Rat) *
                            (20 * u64 * Rg.M_r + 20 * eta64)) →
                      J (rLoN, rHiN, ()) mem := fun rLoN rHiN ⟨h1, h2, h3, h4, h5⟩ => by
                    apply hJ (rLoN, rHiN, ()) mem
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hj1]; omega
                      · tactic => rw [hj1]; exact ⟨by omega, h1, h2, h3, h4, h5⟩
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · -- `bj != 0.0`
                      ftactic =>
                        have ⟨hidx, hidxLt⟩ := bv64_mul_add_col hPn hjLt hiLt hPnMax hPpMax
                        sym =>
                          fsteps_nogrp; fcall hDn; fsteps_nogrp; fcall hUp
                          fsteps_nogrp; fcall hDn; fsteps_nogrp; fcall hUp; fsteps
                          · -- All 4 finite -> continue
                            tactic =>
                              rename_i rP hrP rRLo hrRLo hrRHi hcpLo hcpHi hcrLo
                              have hltIdx : i.toNat + j.toNat * ps.n.toNat < pb.xWs.length := by
                                rw [hPn]; omega
                              have hxE : pb.xWs[i.toNat + j.toNat * ps.n.toNat]'hltIdx =
                                  pb.xWs.getD (j.toNat * P.n + i.toNat) 0#64 :=
                                getElem_eq_getD pb.xWs 0#64 hltIdx (by rw [hPn]; omega)
                              have hxF : f64IsFinite
                                  (pb.xWs[i.toNat + j.toNat * ps.n.toNat]'hltIdx) = true := by
                                rw [hxE]; exact (hxVal iFin jFin).1
                              have hxV : f64ValRat
                                  (pb.xWs[i.toNat + j.toNat * ps.n.toNat]'hltIdx) =
                                  P.X iFin jFin := by
                                rw [hxE]; exact (hxVal iFin jFin).2
                              have hbF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := by
                                rw [hbe]; exact hBetaFin jFin
                              have hbV : f64ValRat (betaWs[j.toNat]'(by omega)) = β jFin := by
                                rw [hbe]
                              have hpLoF : f64IsFinite (ivNextDn rP) = true :=
                                (f64IsFinite_iff_expMask _).mpr hcpLo
                              have hpHiF : f64IsFinite (ivNextUp rP) = true :=
                                (f64IsFinite_iff_expMask _).mpr hcpHi
                              have hrLoNF : f64IsFinite (ivNextDn rRLo) = true :=
                                (f64IsFinite_iff_expMask _).mpr hcrLo
                              have hrHiNF : f64IsFinite (ivNextUp r) = true :=
                                (f64IsFinite_iff_expMask _).mpr hc
                              have hpLoLe := sound_nextDn_fmul hxF hbF hrP hpLoF
                              have hpHiGe := sound_nextUp_fmul hxF hbF hrP hpHiF
                              have hrLoNLe := sound_nextDn_fsub hrLoF hpHiF hrRLo hrLoNF
                              have hrHiNGe := sound_nextUp_fsub hrHiF hpLoF hrRHi hrHiNF
                              have hstep := rangeSum_step (Nat.zero_le _) hjLt
                                (fun q => P.X iFin q * β q)
                              refine ⟨hrLoNF, hrHiNF,
                                by rw [hstep, ← hxV, ← hbV]; grind,
                                by rw [hstep, ← hxV, ← hbV]; grind,
                                fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg => ?_⟩
                              have hBds := l0_regime_pow2_bounds Rg hL0Val.2.2.1
                              have ⟨hTLo, hTHi⟩ := hrTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
                              have hStepT := iv_signed_sub_pair_step hrLoF hrHiF hxF hbF
                                hrP hrRLo hrRHi
                                hjLt P.hp.2 Rg.M_r_nonneg
                                (Rat.le_trans hBds.1 (pow2Z_le_of_le (by omega)))
                                (by rw [hxV, hbV]
                                    exact leaf_primal_prod_abs (R := Rg) hBoxFeas iFin jFin)
                                (by rw [hxV, hbV, show P.y iFin -
                                      rangeSum 0 j.toNat (fun q => P.X iFin q * β q) -
                                      P.X iFin jFin * β jFin = P.y iFin -
                                      rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) by
                                      rw [hstep]; grind]
                                    exact leaf_primal_res_partial_abs (R := Rg)
                                      hBoxFeas iFin (j.toNat + 1) hjLt)
                                hTLo hrLoU hrHiL hTHi
                              have hL := hStepT.2.2.2.2.1
                              have hU := hStepT.2.2.2.2.2.2.2
                              have hSubEq : P.y iFin - rangeSum 0 (j.toNat + 1)
                                  (fun q => P.X iFin q * β q) =
                                  (P.y iFin - rangeSum 0 j.toNat (fun q => P.X iFin q * β q)) -
                                  f64ValRat (pb.xWs[i.toNat + j.toNat * ps.n.toNat]'hltIdx) *
                                  f64ValRat (betaWs[j.toNat]'(by omega)) := by
                                rw [hstep, hxV, hbV]; grind
                              rw [hSubEq]; exact ⟨hL, hU⟩
                          all_goals
                            tactic =>
                              apply hRetErr bwenErrPrimalNonfin
                              · unfold LpuExpMem ivPInfBits bwenErrPrimalNonfin; framecalc
                              · rintro ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, _, _⟩
                                have hltIdx : i.toNat + j.toNat * ps.n.toNat < pb.xWs.length := by
                                  rw [hPn]; omega
                                have hxE : pb.xWs[i.toNat + j.toNat * ps.n.toNat]'hltIdx =
                                    pb.xWs.getD (j.toNat * P.n + i.toNat) 0#64 :=
                                  getElem_eq_getD pb.xWs 0#64 hltIdx (by rw [hPn]; omega)
                                have hxF : f64IsFinite
                                    (pb.xWs[i.toNat + j.toNat * ps.n.toNat]'hltIdx) = true := by
                                  rw [hxE]; exact (hxVal iFin jFin).1
                                have hxV : f64ValRat
                                    (pb.xWs[i.toNat + j.toNat * ps.n.toNat]'hltIdx) =
                                    P.X iFin jFin := by
                                  rw [hxE]; exact (hxVal iFin jFin).2
                                have hbF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := by
                                  rw [hbe]; exact hBetaFin jFin
                                have hbV : f64ValRat (betaWs[j.toNat]'(by omega)) = β jFin := by
                                  rw [hbe]
                                have hstep := rangeSum_step (Nat.zero_le _) hjLt
                                  (fun q => P.X iFin q * β q)
                                have hBds := l0_regime_pow2_bounds Rg hL0Val.2.2.1
                                have ⟨hTLo, hTHi⟩ :=
                                  hrTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
                                have hStepT := iv_signed_sub_pair_step hrLoF hrHiF hxF hbF
                                  (by assumption) (by assumption) (by assumption)
                                  hjLt P.hp.2 Rg.M_r_nonneg
                                  (Rat.le_trans hBds.1 (pow2Z_le_of_le (by omega)))
                                  (by rw [hxV, hbV]
                                      exact leaf_primal_prod_abs (R := Rg) hBoxFeas iFin jFin)
                                  (by rw [hxV, hbV, show P.y iFin -
                                        rangeSum 0 j.toNat (fun q => P.X iFin q * β q) -
                                        P.X iFin jFin * β jFin = P.y iFin -
                                        rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) by
                                        rw [hstep]; grind]
                                      exact leaf_primal_res_partial_abs (R := Rg)
                                        hBoxFeas iFin (j.toNat + 1) hjLt)
                                  hTLo hrLoU hrHiL hTHi
                                first
                                | exact ((f64IsFinite_iff_expMask _).mp hStepT.1) (by assumption)
                                | exact ((f64IsFinite_iff_expMask _).mp hStepT.2.1) (by assumption)
                                | exact ((f64IsFinite_iff_expMask _).mp hStepT.2.2.1)
                                    (by assumption)
                                | exact ((f64IsFinite_iff_expMask _).mp hStepT.2.2.2.1)
                                    (by assumption)
                    · -- `bj == 0.0`
                      tactic =>
                        have hbF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := by
                          rw [hbe]; exact hBetaFin jFin
                        have hb0 : β jFin = 0 := Classical.byContradiction fun hnz => by
                          have hneF : fcmpLeaf .ne .d (betaWs[j.toNat]'(by omega)) 0#64 = false :=
                            by assumption
                          have htrue := (fcmpLeaf_ne_zero_iff hbF).mpr
                            (by dsimp only [β] at hnz; rwa [hbe])
                          rw [htrue] at hneF; cases hneF
                        have hstep : rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q) =
                            rangeSum 0 j.toNat (fun q => P.X iFin q * β q) := by
                          rw [rangeSum_step (Nat.zero_le _) hjLt (fun q => P.X iFin q * β q), hb0]
                          grind
                        refine ⟨hrLoF, hrHiF, by rw [hstep]; exact hrLoU,
                          by rw [hstep]; exact hrHiL,
                          fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg => ?_⟩
                        have ⟨hTLo, hTHi⟩ := hrTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
                        have hcast : ((j.toNat + 1 : Nat) : Rat) = (j.toNat : Rat) + 1 := by
                          rw [Rat.natCast_add]; rfl
                        have hnn : 0 ≤ 20 * u64 * Rg.M_r + 20 * eta64 := by
                          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64)
                            Rg.M_r_nonneg
                          have := eta64_pos; grind
                        have hle : (j.toNat : Rat) * (20 * u64 * Rg.M_r + 20 * eta64) ≤
                            ((j.toNat + 1 : Nat) : Rat) * (20 * u64 * Rg.M_r + 20 * eta64) :=
                          Rat.mul_le_mul_of_nonneg_right (by rw [hcast]; grind) hnn
                        rw [hstep]; exact ⟨by grind, by grind⟩
              · -- Exit inner loop `j = p`: compute `r_abs`, `r2_i`, `fit_hi`
                fsteps
                all_goals
                  fcall hUp; fsteps_nogrp; fcall hUp; fsteps
                  · tactic => rw [hi1]; omega
                  · tactic =>
                      rename_i hgtR rR2 hrR2 hrFit hcr2
                      have hjEq : j.toNat = P.p := by omega
                      rw [hjEq, lpu_res_row_eq] at hrLoU hrHiL
                      have hr2F : f64IsFinite (ivNextUp rR2) = true :=
                        (f64IsFinite_iff_expMask _).mpr hcr2
                      have hfitNF : f64IsFinite (ivNextUp r) = true :=
                        (f64IsFinite_iff_expMask _).mpr hc
                      have hR2Match : floatResultRel .d (UnpackedFloat.mul .binary64
                          (unpackFloat .d (let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
                            let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
                            if fcmpLeaf .gt .d aLo aHi then aLo else aHi))
                          (unpackFloat .d (let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
                            let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
                            if fcmpLeaf .gt .d aLo aHi then aLo else aHi))) rR2 := by
                        dsimp only
                        first
                        | (rw [ite_eq_left hgtR]; exact hrR2)
                        | (rw [ite_eq_right (by rw [hgtR]; decide)]; exact hrR2)
                      have hRowSound := lpu_fit_row_sound hrLoF hrHiF hfitF hrLoU hrHiL
                        hR2Match hrFit hr2F hfitNF
                      have hstep := rangeSum_step (Nat.zero_le _) hiLt
                        (fun k => ratSq (P.res β k))
                      refine ⟨by rw [hi1]; omega, hfitNF,
                        by rw [hi1, hstep]; grind,
                        fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg => ?_⟩
                      have ⟨hTLo, hTHi⟩ := hrTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
                      rw [hjEq, lpu_res_row_eq] at hTLo hTHi
                      have hRowT := leaf_primal_fit_row_step hL0Val hReg hBoxFeas iFin hfitF
                        hrLoF hrHiF hTLo hrLoU hrHiL hTHi
                        hR2Match hrFit hfitL
                        (hfitU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg)
                      rw [hi1]; exact hRowT.2.2.2
                  all_goals
                    tactic =>
                      apply hRetErr bwenErrPrimalNonfin
                      · unfold LpuExpMem ivPInfBits bwenErrPrimalNonfin; framecalc
                      · rintro ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, _, _⟩
                        have hjEq : j.toNat = P.p := by omega
                        rw [hjEq, lpu_res_row_eq] at hrLoU hrHiL
                        have ⟨hTLo, hTHi⟩ := hrTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
                        rw [hjEq, lpu_res_row_eq] at hTLo hTHi
                        have hR2Match : ∃ rR2 rFit,
                            floatResultRel .d (UnpackedFloat.mul .binary64
                              (unpackFloat .d (let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
                                let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
                                if fcmpLeaf .gt .d aLo aHi then aLo else aHi))
                              (unpackFloat .d (let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
                                let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
                                if fcmpLeaf .gt .d aLo aHi then aLo else aHi))) rR2 ∧
                            floatResultRel .d (UnpackedFloat.add .binary64
                              (unpackFloat .d fitHi) (unpackFloat .d (ivNextUp rR2))) rFit ∧
                            ((ivNextUp rR2 &&& 0x7FF0000000000000#64) = 0x7FF0000000000000#64 ∨
                             (ivNextUp rFit &&& 0x7FF0000000000000#64) =
                               0x7FF0000000000000#64) := by
                          refine ⟨_, _, ?_, by assumption, ?_⟩
                          · dsimp only
                            first
                            | (rw [ite_eq_left (by assumption)]; assumption)
                            | (rw [ite_eq_right (by
                                have hF : fcmpLeaf .gt .d (rLo &&& 0x7FFFFFFFFFFFFFFF#64)
                                    (rHi &&& 0x7FFFFFFFFFFFFFFF#64) = false := by assumption
                                rw [hF]; decide)]; assumption)
                          · first
                            | exact Or.inl (by assumption)
                            | exact Or.inr (by assumption)
                        obtain ⟨rR2, rFit, hR2M, hFitM, hBad⟩ := hR2Match
                        have hRowT := leaf_primal_fit_row_step hL0Val hReg hBoxFeas iFin hfitF
                          hrLoF hrHiF hTLo hrLoU hrHiL hTHi
                          hR2M hFitM hfitL
                          (hfitU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg)
                        rcases hBad with hbad1 | hbad2
                        · exact ((f64IsFinite_iff_expMask _).mp hRowT.1) hbad1
                        · exact ((f64IsFinite_iff_expMask _).mp hRowT.2.1) hbad2
      · -- Exit Loop 2 (`i = n`): `half_fit_hi = f64_next_up(0.5 * fit_hi)`
        fcall hUp
        fsteps_nogrp
        · -- `half_fit_hi` finite -> dispatch to `lpu_pen_loop_wp`
          ftactic =>
            have hiEq : i.toNat = P.n := by omega
            rw [hiEq, lpu_rangeSum_full] at hfitL
            have hHalfF : f64IsFinite (ivNextUp _) = true :=
              (f64IsFinite_iff_expMask _).mpr (by assumption)
            exact lpu_pen_loop_wp hUp rfl hVal hL0Val hlamLen hbetaLen hlamVal hBetaFin hBoxFeas
              hfitF rfl hHalfF (by assumption) hfitL
              (fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg => by
                have hU := hfitU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
                rw [hiEq, lpu_rangeSum_full] at hU
                unfold normSq; dsimp only [β] at hU ⊢; grind)
              hmSaved hRetErr hRetOk
        · -- Non-finite `half_fit_hi` -> fail closed (contradicts regime!)
          tactic =>
            apply hRetErr bwenErrPrimalNonfin
            · unfold LpuExpMem ivPInfBits bwenErrPrimalNonfin; framecalc
            · rintro ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, _, _⟩
              have hiEq : i.toNat = P.n := by omega
              rw [hiEq, lpu_rangeSum_full] at hfitL
              have hFitU := hfitU loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
              rw [hiEq, lpu_rangeSum_full] at hFitU
              have hhF := lpu_half_fit_finite hL0Val hReg hBoxFeas hfitF (by assumption)
                hfitL hFitU
              exact ((f64IsFinite_iff_expMask _).mp hhF) hc

/-! ## 5. Phase 1 & Entry: `bwen_l0_vsolv_leaf_primal_upper_wp` -/

set_option maxHeartbeats 400000 in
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
        L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        f64ValRat pHi ≤ unifiedL0Obj P lam0 β + l0LeafPrimalFpErr Rg M_lam0) →
      (∀ k : Fin P.p, f64IsFinite (betaWs.getD k.val 0#64) = true) →
      P.BoxFeas β → Q (true, ()) m' :=
    fun pHi m' hm' hpF hObj hTight hbf hbox =>
      hQ true { out0 with P_hi := pHi } m' ((hMemEq _ m').mpr hm')
        (fun _ => ⟨hpF, hbf, hbox, hObj⟩)
        (fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg _ _ =>
          ⟨rfl, hTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg⟩)
  clear hm
  have hmExp := hmSaved
  unfold LpuExpMem at hmExp
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (j, ()) => j.toNat ≤ P.p ∧
          ∀ k : Fin P.p, k.val < j.toNat →
            f64IsFinite (betaWs.getD k.val 0#64) = true ∧
            loSat (P.lo k) (β k) ∧ hiSat (P.hi k) (β k))
        (fun (j, ()) => P.p - j.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (j, ()) hinv1 ih1 => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
      · rcases hinv1 with ⟨hjLe, hboxSoFar⟩
        sym =>
          fsteps_nogrp
          · -- `j < p`: check `iv_is_finite(bj) && lo[j] <= bj && bj <= hi[j]`
            fstep
            ftactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
              sym =>
                fsteps
                · tactic => rw [hj1]; omega
                · tactic =>
                    refine ⟨by rw [hj1]; omega, fun k hk => ?_⟩
                    rw [hj1] at hk
                    by_cases hkj : k.val = j.toNat
                    · have hbe : betaWs[j.toNat]'(by omega) = betaWs.getD k.val 0#64 :=
                        getElem_eq_getD betaWs 0#64 (by omega) hkj.symm
                      have hloE : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD k.val 0#64 :=
                        getElem_eq_getD pb.loWs 0#64 (by omega) hkj.symm
                      have hhiE : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD k.val 0#64 :=
                        getElem_eq_getD pb.hiWs 0#64 (by omega) hkj.symm
                      have hbf : f64IsFinite (betaWs.getD k.val 0#64) = true := by
                        rw [← hbe]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                      have hloS : loSat (P.lo k) (β k) := by
                        have hle : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega))
                            (betaWs[j.toNat]'(by omega)) = true := by assumption
                        rw [hloE, hbe] at hle
                        exact loSat_of_fcmpLe (hCoordVal k).2.2.2.2.2.2.1 hbf hle
                      have hhiS : hiSat (P.hi k) (β k) := by
                        have hle : fcmpLeaf .le .d (betaWs[j.toNat]'(by omega))
                            (pb.hiWs[j.toNat]'(by omega)) = true := by assumption
                        rw [hhiE, hbe] at hle
                        exact hiSat_of_fcmpLe (hCoordVal k).2.2.2.2.2.2.2 hbf hle
                      exact ⟨hbf, hloS, hhiS⟩
                    · exact hboxSoFar k (by omega)
                · tactic =>
                    apply hRetErr bwenErrPrimalInfeas
                    · unfold LpuExpMem ivPInfBits bwenErrPrimalInfeas; framecalc
                    · rintro ⟨_, _, _, _, _, _, _, _, hbf, hbox⟩
                      have hbe : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
                        getElem_eq_getD betaWs 0#64 (by omega) rfl
                      have hhiE : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
                        getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                      have hle := fcmpLe_of_hiSat (hCoordVal ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.2
                        (hbf ⟨j.toNat, hjLt⟩) (hbox ⟨j.toNat, hjLt⟩).2
                      rw [← hbe, ← hhiE] at hle
                      exact Bool.noConfusion (hle.symm.trans (by assumption) : true = false)
                · tactic =>
                    apply hRetErr bwenErrPrimalInfeas
                    · unfold LpuExpMem ivPInfBits bwenErrPrimalInfeas; framecalc
                    · rintro ⟨_, _, _, _, _, _, _, _, hbf, hbox⟩
                      have hbe : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
                        getElem_eq_getD betaWs 0#64 (by omega) rfl
                      have hloE : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
                        getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                      have hle := fcmpLe_of_loSat (hCoordVal ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.1
                        (hbf ⟨j.toNat, hjLt⟩) (hbox ⟨j.toNat, hjLt⟩).1
                      rw [← hbe, ← hloE] at hle
                      exact Bool.noConfusion (hle.symm.trans (by assumption) : true = false)
                · tactic =>
                    apply hRetErr bwenErrPrimalInfeas
                    · unfold LpuExpMem ivPInfBits bwenErrPrimalInfeas; framecalc
                    · rintro ⟨_, _, _, _, _, _, _, _, hbf, _⟩
                      have hbe : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
                        getElem_eq_getD betaWs 0#64 (by omega) rfl
                      have hfin := (f64IsFinite_iff_expMask _).mp (hbf ⟨j.toNat, hjLt⟩)
                      rw [← hbe] at hfin; exact hfin (by assumption)
          · -- Exit Loop 1 (`j = p`): dispatch to `lpu_fit_loop_wp`
            ftactic =>
              have hBetaFin : ∀ k : Fin P.p, f64IsFinite (betaWs.getD k.val 0#64) = true :=
                fun k => (hboxSoFar k (by omega)).1
              have hBoxFeas : P.BoxFeas β :=
                fun k => ⟨(hboxSoFar k (by omega)).2.1, (hboxSoFar k (by omega)).2.2⟩
              exact lpu_fit_loop_wp hUp hDn rfl rfl hVal hL0Val hlamLen hbetaLen hlamVal
                hBetaFin hBoxFeas hmSaved hRetErr
                (fun pHi m' hm' hpF hObj hTight => hRetOk pHi m' hm' hpF hObj hTight
                  hBetaFin hBoxFeas)

#assert_std3 bwen_l0_vsolv_leaf_primal_upper_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalWp
