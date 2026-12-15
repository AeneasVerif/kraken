/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2BallTrigMath
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallMath
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2CheckTrigBaseWp`: FrameCalc V2.10 WPs for 8 Base Trig Ball Helpers

Verifies functions `18`–`25` of `slvs2_krawczyk_checker.h` (`<= std3`, `0 sorry`, FrameCalc V2.10):
1. `slvs2_ball_err_from_abs`
2. `slvs2_ball_pack_signed`
3. `slvs2_ball_from_i64`
4. `slvs2_ball_unit_interval`
5. `slvs2_ball_mid_lt_pow2`
6. `slvs2_ball_rad_lt_pow2`
7. `slvs2_ball_mid_floor_i64`
8. `slvs2_ball_abs_lt_one`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2TrigBaseWp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Helpers
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Auxiliary `BitVec` & `Join` Helpers -/

private theorem wp_join1_pure_tb {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem bv64_neg_abs_toInt (m : BitVec 64) :
    let neg : BitVec 64 := if m.toInt < 0 then 1#64 else 0#64
    let am : BitVec 64 := if neg ≠ 0#64 then 0#64 - m else m
    (if neg ≠ 0#64 then -(Int.ofNat am.toNat) else Int.ofNat am.toNat) = m.toInt := by
  dsimp only
  have hlt := m.isLt
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have hmI := BitVec.toInt_eq_toNat_cond m
  by_cases h : m.toInt < 0
  · have hlt0 : m.toInt < 0 := h
    have h1ne : (1#64 : BitVec 64) ≠ 0#64 := by decide
    simp only [h, ↓reduceIte]
    rw [ite_eq_left h1ne, ite_eq_left h1ne]
    have hsub : (0#64 - m).toNat = 2 ^ 64 - m.toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      split at hmI <;> omega
    rw [hsub, hmI]; rw [hmI] at hlt0
    split at hlt0 <;> split <;> simp only [Int.ofNat_eq_natCast] <;> omega
  · have hge0 : ¬ m.toInt < 0 := h
    have h0ne : ¬ ((0#64 : BitVec 64) ≠ 0#64) := fun hf => hf rfl
    simp only [h, h0ne, ↓reduceIte]
    rw [hmI]; rw [hmI] at hge0
    split at hge0 <;> split <;> simp only [Int.ofNat_eq_natCast] <;> omega

private theorem bv64_abs_toNat_eq (m : BitVec 64) :
    (if m.toInt < 0 then 0#64 - m else m).toNat = m.toInt.natAbs := by
  have hlt := m.isLt
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have hmI := BitVec.toInt_eq_toNat_cond m
  by_cases h : m.toInt < 0
  · simp only [h, ↓reduceIte]
    have hsub : (0#64 - m).toNat = 2 ^ 64 - m.toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      split at hmI <;> omega
    rw [hsub, hmI]; split at hmI <;> omega
  · simp only [h, ↓reduceIte]
    rw [hmI]; split at hmI <;> omega

private theorem f64_one_bits_sound :
    f64BitsIsFinite 0x3FF0000000000000#64 = true ∧
    f64BitsToRat 0x3FF0000000000000#64 = 1 := by
  refine ⟨by decide, ?_⟩
  unfold f64BitsToRat f64SignBit f64ExpBits f64FracBits dyadicVal
  have h1 : (0x3FF0000000000000#64 >>> 63 != 0#64) = false := by decide
  have h3 : ((0x3FF0000000000000#64 &&& 0xFFFFFFFFFFFFF#64).toNat) = 0 := by decide
  have h4 : ((0x3FF0000000000000#64 >>> 52) &&& 0x7FF#64).toNat = 1023 := by decide
  simp only [h1, h4, Bool.false_eq_true, ↓reduceIte]
  rw [h3]
  have hneg : ¬ (0 : Int) ≤ Int.ofNat 1023 - 1075 := by decide
  rw [ite_eq_right hneg]
  have h52 : (-(Int.ofNat 1023 - 1075)).toNat = 52 := by decide
  have h152 : (1 <<< 52 + 0 : Nat) = 2 ^ 52 := by decide
  rw [h52]
  change (Int.ofNat (1 <<< 52 + 0) : Rat) / (2 : Rat) ^ 52 = 1
  have hpow2 : (Int.ofNat (2 ^ 52) : Rat) = (2 : Rat) ^ 52 := by
    rw [Int.ofNat_eq_natCast, Rat.intCast_natCast, Rat.natCast_pow]; rfl
  rw [h152, hpow2]
  have hpos : (0 : Rat) < (2 : Rat) ^ 52 := Rat.pow_pos (by decide)
  rw [Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)]

private theorem bv32_setWidth64_toNat_tb (r : BitVec 32) : (r.setWidth 64).toNat = r.toNat := by
  have hr := r.isLt
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem fb64_wf_exp_bound {w : Fb64Word} (hwf : w.Wf) (hfin : w.rad_m ≠ fb64IndetRad) :
    Int.ofNat (w.exp.signExtend 64).toInt.natAbs ≤ 2 ^ 40 ∧
    (w.exp.signExtend 64).toInt = w.exp.toInt ∧
    w.mid_m.toInt.natAbs < 2 ^ 60 ∧
    w.rad_m.toNat < 2 ^ 30 := by
  have hF := hwf.resolve_left hfin
  have hse : (w.exp.signExtend 64).toInt = w.exp.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have hm : w.mid_m.toInt.natAbs < 2 ^ 60 := by
    have h := hF.1; unfold fb64MaxMid at h
    have h1 : ((1 <<< 60 : Int) - 1) = 2 ^ 60 - 1 := by decide
    rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
  have hr : w.rad_m.toNat < 2 ^ 30 := by
    have h := hF.2.1; unfold fb64MaxRad at h; omega
  have he : w.exp.toInt.natAbs ≤ 2 ^ 29 := by
    have h := hF.2.2; unfold fb64MaxExp at h
    have h1 : (1 <<< 29 : Int) = 2 ^ 29 := by decide
    rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
  refine ⟨?_, hse, hm, hr⟩
  rw [hse]; simp only [Int.ofNat_eq_natCast]; omega

/-! ## 2. WPs for Functions `18`–`25` -/

public section

/-- WP for `slvs2_ball_err_from_abs` (fn 18). -/
theorem slvs2_ball_err_from_abs_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, slvs2BallErrFromAbsSpec xs m Q X →
      Func.wp Γ slvs2_ball_err_from_abs.body xs m Q X := by
  dsimp [slvs2_ball_err_from_abs]
  rintro ⟨errPtr, aPtr, ⟨⟩⟩ m Q X ⟨wa, R, ⟨hldM, hldR, hldE, hWfA⟩, hMem, hQ⟩
  unfold Func.wp slvs2_ball_err_from_abs_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, hldR, ?_⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine hIndet _ _ _ _ ⟨R, hMem, fun w m' hwf hEnc hm' =>
              hQ w m' hwf (fun _ δ _ _ => hEnc δ) hm'⟩
        · ftactic =>
            have hfin : wa.rad_m ≠ fb64IndetRad := hc
            obtain ⟨hExpBd, hse, hMaxMid, hMaxRad⟩ := fb64_wf_exp_bound hWfA hfin
            refine ⟨_, hldM, ?_⟩
            let amBV := if wa.mid_m.toInt < 0 then 0#64 - wa.mid_m else wa.mid_m
            have hamN : amBV.toNat = wa.mid_m.toInt.natAbs := bv64_abs_toNat_eq wa.mid_m
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join1_pure_tb amBV ?_ (fun J hJ => ?_)
                · intro _
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨_, hldE, ?_⟩
                      have huN : (amBV + wa.rad_m.setWidth 64).toNat =
                          wa.mid_m.toInt.natAbs + wa.rad_m.toNat := by
                        have hrN := bv32_setWidth64_toNat_tb wa.rad_m
                        have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
                        have h260 : (2 ^ 60 : Nat) = 1152921504606846976 := by decide
                        have h230 : (2 ^ 30 : Nat) = 1073741824 := by decide
                        rw [BitVec.toNat_add, hamN, hrN, Nat.mod_eq_of_lt (by omega)]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine hPack _ _ _ _ ⟨R, ?_, hMem, fun w m' hwf hEnc hm' => ?_⟩
                          · exact hExpBd
                          refine hQ w m' hwf (slvs2_ball_err_from_abs_sound
                            (fun h => absurd h hfin) (fun _ δ h1 h2 => ?_)) hm'
                          have hEnc' := hEnc δ
                          have hneF : ¬ ((0 : BitVec 64) ≠ 0#64) := fun h => h rfl
                          have hzN : (0 : BitVec 64).toNat = 0 := rfl
                          have h0z : Int.ofNat 0 = 0 := rfl
                          have hlo : dyadicVal ((if (0 : BitVec 64) ≠ 0#64 then
                              -(Int.ofNat (0 : BitVec 64).toNat) else
                              Int.ofNat (0 : BitVec 64).toNat) -
                              Int.ofNat (amBV + wa.rad_m.setWidth 64).toNat)
                              (wa.exp.signExtend 64).toInt =
                              -dyadicVal (Int.ofNat (wa.mid_m.toInt.natAbs + wa.rad_m.toNat))
                                wa.exp.toInt := by
                            rw [ite_eq_right hneF, hzN, h0z, Int.zero_sub, huN, hse,
                              slvs_dyadicVal_neg]
                          have hhi : dyadicVal ((if (0 : BitVec 64) ≠ 0#64 then
                              -(Int.ofNat (0 : BitVec 64).toNat) else
                              Int.ofNat (0 : BitVec 64).toNat) +
                              Int.ofNat (amBV + wa.rad_m.setWidth 64).toNat)
                              (wa.exp.signExtend 64).toInt =
                              dyadicVal (Int.ofNat (wa.mid_m.toInt.natAbs + wa.rad_m.toNat))
                                wa.exp.toInt := by
                            rw [ite_eq_right hneF, hzN, h0z, Int.zero_add, huN, hse]
                          rw [hlo, hhi] at hEnc'
                          exact hEnc' h1 h2
                · sym =>
                    fsteps
                    · tactic =>
                        have hneg : wa.mid_m.toInt < 0 := BitVec.slt_iff_toInt_lt.mp (by assumption)
                        have heq : 0#64 - wa.mid_m = amBV := (ite_eq_left hneg).symm
                        simpa [heq] using hJ
                    · tactic =>
                        have hnn : ¬ wa.mid_m.toInt < 0 := fun h =>
                          Bool.false_ne_true
                            ((by assumption : wa.mid_m.slt 0#64 = false).symm.trans
                              (BitVec.slt_iff_toInt_lt.mpr h))
                        have heq : wa.mid_m = amBV := (ite_eq_right hnn).symm
                        simpa [heq] using hJ

/-- WP for `slvs2_ball_pack_signed` (fn 19). -/
theorem slvs2_ball_pack_signed_wp (Γ : Env)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, slvs2BallPackSignedSpec xs m Q X →
      Func.wp Γ slvs2_ball_pack_signed.body xs m Q X := by
  dsimp [slvs2_ball_pack_signed]
  rintro ⟨resPtr, mVal, rad, exp, ⟨⟩⟩ m Q X ⟨R, hExpBd, hMem, hQ⟩
  unfold Func.wp slvs2_ball_pack_signed_body
  let negBV : BitVec 64 := if mVal.toInt < 0 then 1#64 else 0#64
  let amBV : BitVec 64 := if negBV ≠ 0#64 then 0#64 - mVal else mVal
  have hsEq : (if negBV ≠ 0#64 then -(Int.ofNat amBV.toNat) else Int.ofNat amBV.toNat) =
      mVal.toInt := bv64_neg_abs_toInt mVal
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join1_pure_tb negBV ?_ (fun J1 hJ1 => ?_)
      · intro _
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join1_pure_tb amBV ?_ (fun J2 hJ2 => ?_)
            · intro _
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine hPack _ _ _ _ ⟨R, hExpBd, hMem, fun w m' hwf hEnc hm' => ?_⟩
                  rw [hsEq] at hEnc
                  exact hQ w m' hwf hEnc hm'
            · sym =>
                fsteps
                · tactic =>
                    have hne : negBV ≠ 0#64 := by assumption
                    have heq : 0#64 - mVal = amBV := (ite_eq_left hne).symm
                    simpa [heq] using hJ2
                · tactic =>
                    have heq0 : negBV = 0#64 := by assumption
                    have hnot : ¬ negBV ≠ 0#64 := fun h => h heq0
                    have heq : mVal = amBV := (ite_eq_right hnot).symm
                    simpa [heq] using hJ2
      · sym =>
          fsteps
          · tactic =>
              have hneg : mVal.toInt < 0 := BitVec.slt_iff_toInt_lt.mp (by assumption)
              have heq : 1#64 = negBV := (ite_eq_left hneg).symm
              simpa [heq] using hJ1
          · tactic =>
              have hnn : ¬ mVal.toInt < 0 := fun h =>
                Bool.false_ne_true
                  ((by assumption : mVal.slt 0#64 = false).symm.trans
                    (BitVec.slt_iff_toInt_lt.mpr h))
              have heq : 0#64 = negBV := (ite_eq_right hnn).symm
              simpa [heq] using hJ1

/-- WP for `slvs2_ball_from_i64` (fn 20). -/
theorem slvs2_ball_from_i64_wp (Γ : Env)
    (hPackS : Γ.Has "slvs2_ball_pack_signed" slvs2BallPackSignedSpec) :
    ∀ xs m Q X, slvs2BallFromI64Spec xs m Q X →
      Func.wp Γ slvs2_ball_from_i64.body xs m Q X := by
  dsimp [slvs2_ball_from_i64]
  rintro ⟨resPtr, k, ⟨⟩⟩ m Q X ⟨R, hMem, hQ⟩
  unfold Func.wp slvs2_ball_from_i64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hPackS _ _ _ _ ⟨R, by decide, hMem, fun w m' hwf hEnc hm' => ?_⟩
      have hzN : (0 : BitVec 64).toNat = 0 := rfl
      have hzI : (0 : BitVec 64).toInt = 0 := rfl
      have h0z : Int.ofNat 0 = 0 := rfl
      have h0 : dyadicVal (k.toInt - Int.ofNat (0 : BitVec 64).toNat) (0 : BitVec 64).toInt =
          (k.toInt : Rat) := by
        rw [dyadicVal_eq_zpow, hzN, hzI, h0z, Int.sub_zero]; grind
      have h1 : dyadicVal (k.toInt + Int.ofNat (0 : BitVec 64).toNat) (0 : BitVec 64).toInt =
          (k.toInt : Rat) := by
        rw [dyadicVal_eq_zpow, hzN, hzI, h0z, Int.add_zero]; grind
      have hEnc' := hEnc (CReal.ofRat (k.toInt : Rat))
      change CReal.ofRat (dyadicVal (k.toInt - Int.ofNat (0 : BitVec 64).toNat)
          (0 : BitVec 64).toInt) ≤ _ →
        _ ≤ CReal.ofRat (dyadicVal (k.toInt + Int.ofNat (0 : BitVec 64).toNat)
          (0 : BitVec 64).toInt) → _ at hEnc'
      rw [h0, h1] at hEnc'
      exact hQ w m' hwf (hEnc' (CReal.le_refl _) (CReal.le_refl _)) hm'

/-- WP for `slvs2_ball_unit_interval` (fn 21). -/
theorem slvs2_ball_unit_interval_wp (Γ : Env)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, slvs2BallUnitIntervalSpec xs m Q X →
      Func.wp Γ slvs2_ball_unit_interval.body xs m Q X := by
  dsimp [slvs2_ball_unit_interval]
  rintro ⟨resPtr, ⟨⟩⟩ m Q X ⟨R, hMem, hQ⟩
  unfold Func.wp slvs2_ball_unit_interval_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hPack _ _ _ _ ⟨R, by decide, hMem, fun w m' hwf hEnc hm' => ?_⟩
      simp only [BitVec.toInt_zero] at hEnc
      have hsc := slvs2_ball_unit_interval_encloses hEnc
      exact hQ w m' hwf hsc.1 hsc.2 hm'

/-- WP for `slvs2_ball_mid_lt_pow2` (fn 22). -/
theorem slvs2_ball_mid_lt_pow2_wp (Γ : Env) :
    ∀ xs m Q X, slvs2BallMidLtPow2Spec xs m Q X →
      Func.wp Γ slvs2_ball_mid_lt_pow2.body xs m Q X := by
  dsimp [slvs2_ball_mid_lt_pow2]
  rintro ⟨aPtr, lim, ⟨⟩⟩ m Q X ⟨wa, R, ⟨hldM, _, hldE, _⟩, _, hQ⟩
  unfold Func.wp slvs2_ball_mid_lt_pow2_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, hldM, ?_⟩
      sym =>
        fsteps_nogrp
        · tactic => exact Or.inr rfl
        · tactic =>
            intro _ _
            have hm0 : wa.mid_m.toInt = 0 := by
              have h0 : wa.mid_m = 0#64 := hc
              rw [h0]; rfl
            rw [hm0, dyadicVal_zero, Rat.abs_of_nonneg (by decide)]; decide
        · ftactic =>
            have hmNeBV : wa.mid_m ≠ 0#64 := hc
            have hmNe : wa.mid_m.toInt ≠ 0 := fun h0 =>
              hmNeBV (BitVec.eq_of_toInt_eq (by simpa using h0))
            let amBV := if wa.mid_m.toInt < 0 then 0#64 - wa.mid_m else wa.mid_m
            have hamN : amBV.toNat = wa.mid_m.toInt.natAbs := bv64_abs_toNat_eq wa.mid_m
            have hamEq : amBV = BitVec.ofNat 64 wa.mid_m.toInt.natAbs := by
              apply BitVec.eq_of_toNat_eq
              rw [hamN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
              have := wa.mid_m.isLt; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join1_pure_tb amBV ?_ (fun J hJ => ?_)
                · intro _
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨_, hldE, ?_⟩
                      sym =>
                        fsteps
                        · tactic => exact Or.inr rfl
                        · tactic =>
                            intro hlim _
                            have hltBV : ((63#64 - amBV.clz) + wa.exp.signExtend 64).toInt <
                                lim.toInt := BitVec.slt_iff_toInt_lt.mp (by assumption)
                            rw [hlim] at hltBV
                            have hse : (wa.exp.signExtend 64).toInt = wa.exp.toInt :=
                              BitVec.toInt_signExtend_of_le (by decide)
                            have hclzLe : amBV.clz.toNat ≤ 63 := by
                              have hne : amBV ≠ 0#64 := fun h0 => by
                                have := congrArg BitVec.toNat h0
                                rw [hamN] at this
                                exact hmNe (Int.natAbs_eq_zero.mp this)
                              rw [BitVec.toNat_clz]
                              simp only [show amBV ≠ 0 from hne, ↓reduceIte]
                              have hpos : amBV.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
                              have hlg := (Nat.log2_lt hpos).mpr amBV.isLt
                              omega
                            have h63s : (63#64 - amBV.clz).toInt =
                                Int.ofNat (63 - amBV.clz.toNat) := by
                              rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
                              have h63 : (63#64 : BitVec 64).toNat = 63 := rfl
                              rw [h63]
                              have hsub : (2 ^ 64 - amBV.clz.toNat + 63) % 2 ^ 64 =
                                  63 - amBV.clz.toNat := by
                                have : 2 ^ 64 - amBV.clz.toNat + 63 =
                                    2 ^ 64 + (63 - amBV.clz.toNat) := by omega
                                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                              rw [hsub]
                              have hlt263 : 2 * (63 - amBV.clz.toNat) < 2 ^ 64 := by omega
                              simp only [hlt263, ↓reduceIte, Int.ofNat_eq_natCast]
                            have hexpSmall : wa.exp.toInt.natAbs ≤ 2 ^ 31 := by
                              have := wa.exp.isLt
                              rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
                            have haddInt : ((63#64 - amBV.clz) + wa.exp.signExtend 64).toInt =
                                Int.ofNat (63 - amBV.clz.toNat) + wa.exp.toInt := by
                              have hlo : -(2 ^ 63 : Int) ≤
                                  (63#64 - amBV.clz).toInt + (wa.exp.signExtend 64).toInt := by
                                rw [h63s, hse]; simp only [Int.ofNat_eq_natCast]; omega
                              have hhi : (63#64 - amBV.clz).toInt + (wa.exp.signExtend 64).toInt <
                                  2 ^ 63 := by
                                rw [h63s, hse]; simp only [Int.ofNat_eq_natCast]; omega
                              rw [BitVec.toInt_add, h63s, hse]
                              have hmod : (Int.ofNat (63 - amBV.clz.toNat) + wa.exp.toInt).bmod
                                  (2 ^ 64) = Int.ofNat (63 - amBV.clz.toNat) + wa.exp.toInt := by
                                rw [Int.bmod_eq_of_le] <;>
                                  simp only [Int.ofNat_eq_natCast] <;> omega
                              exact hmod
                            rw [haddInt, BitVec.toInt_zero] at hltBV
                            rw [hamEq] at hltBV
                            have hmLt64 : wa.mid_m.toInt.natAbs < 2 ^ 64 := by
                              have := wa.mid_m.isLt
                              rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
                            exact slvs2_ball_mid_lt_one_of_clz hmNe hmLt64 hltBV
                        · tactic => exact Or.inl rfl
                        · tactic => intro _ h01; exact absurd h01 (by decide)
                · sym =>
                    fsteps
                    · tactic =>
                        have hneg : wa.mid_m.toInt < 0 := BitVec.slt_iff_toInt_lt.mp (by assumption)
                        have heq : 0#64 - wa.mid_m = amBV := (ite_eq_left hneg).symm
                        simpa [heq] using hJ
                    · tactic =>
                        have hnn : ¬ wa.mid_m.toInt < 0 := fun h =>
                          Bool.false_ne_true
                            ((by assumption : wa.mid_m.slt 0#64 = false).symm.trans
                              (BitVec.slt_iff_toInt_lt.mpr h))
                        have heq : wa.mid_m = amBV := (ite_eq_right hnn).symm
                        simpa [heq] using hJ

/-- WP for `slvs2_ball_rad_lt_pow2` (fn 23). -/
theorem slvs2_ball_rad_lt_pow2_wp (Γ : Env) :
    ∀ xs m Q X, slvs2BallRadLtPow2Spec xs m Q X →
      Func.wp Γ slvs2_ball_rad_lt_pow2.body xs m Q X := by
  dsimp [slvs2_ball_rad_lt_pow2]
  rintro ⟨aPtr, lim, ⟨⟩⟩ m Q X ⟨wa, R, ⟨_, hldR, hldE, _⟩, _, hQ⟩
  unfold Func.wp slvs2_ball_rad_lt_pow2_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, hldR, ?_⟩
      sym =>
        fsteps_nogrp
        · tactic => exact Or.inr rfl
        · ftactic =>
            refine ⟨_, hldE, ?_⟩
            sym =>
              fsteps
              · tactic => exact Or.inr rfl
              · tactic => exact Or.inl rfl

/-- WP for `slvs2_ball_mid_floor_i64` (fn 24). -/
theorem slvs2_ball_mid_floor_i64_wp (Γ : Env) :
    ∀ xs m Q X, slvs2BallMidFloorI64Spec xs m Q X →
      Func.wp Γ slvs2_ball_mid_floor_i64.body xs m Q X := by
  dsimp [slvs2_ball_mid_floor_i64]
  rintro ⟨aPtr, ⟨⟩⟩ m Q X ⟨wa, R, ⟨hldM, _, hldE, _⟩, _, hQ⟩
  unfold Func.wp slvs2_ball_mid_floor_i64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, hldM, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨_, hldE, ?_⟩
          sym =>
            fsteps
            all_goals tactic => exact hQ _

/-- WP for `slvs2_ball_abs_lt_one` (fn 25). -/
theorem slvs2_ball_abs_lt_one_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec) :
    ∀ xs m Q X, slvs2BallAbsLtOneSpec xs m Q X →
      Func.wp Γ slvs2_ball_abs_lt_one.body xs m Q X := by
  dsimp [slvs2_ball_abs_lt_one]
  rintro ⟨aPtr, workPtr, ⟨⟩⟩ m Q X ⟨wa, wks, R, hWfA, hLen, hMem, hQ⟩
  rcases wks with _ | ⟨w0, _ | ⟨w1, _ | ⟨_, _⟩⟩⟩ <;> simp at hLen
  have hReadsA0 : Fb64Reads m aPtr wa := fb64WordAt_reads (by fperm hMem) hWfA
  unfold Func.wp slvs2_ball_abs_lt_one_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, hReadsA0.2.1, ?_⟩
      sym =>
        fsteps_nogrp
        · tactic =>
            exact hQ 0#64 [w0, w1] m (Or.inl rfl) rfl hMem (fun h => absurd h (by decide))
        · ftactic =>
            have hfin : wa.rad_m ≠ fb64IndetRad := hc
            have hM0 : (Fb64Slot workPtr ⋆
                (Fb64WordAt aPtr wa ⋆ Fb64WordAt (workPtr + 16#64) w1 ⋆ R)) m := by
              have hMem' := hMem
              simp only [Slvs2Fb64ArrayAt] at hMem'
              exact fb64WordAt_to_slot (by fperm hMem')
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine hFromF64 _ _ _ _ ⟨_, hM0, fun w0' m1 hwf0 hF0 _ hm1 => ?_⟩
            have hOneEnc : w0'.Encloses 1 := by
              have h := hF0 f64_one_bits_sound.1
              have hf1 : f64BitsToRat 0x3FF0000000000000#64 = 1 := f64_one_bits_sound.2
              change w0'.Encloses (CReal.ofRat (f64BitsToRat 0x3FF0000000000000#64)) at h
              rwa [hf1, CReal.ofRat_one] at h
            have hR0_1 : Fb64Reads m1 workPtr w0' := fb64WordAt_reads hm1 hwf0
            have hRA_1 : Fb64Reads m1 aPtr wa := fb64WordAt_reads (by fperm hm1) hWfA
            have hSlot1_1 : (Fb64Slot (workPtr + 16#64) ⋆
                (Fb64WordAt workPtr w0' ⋆ Fb64WordAt aPtr wa ⋆ R)) m1 :=
              fb64WordAt_to_slot (by fperm hm1)
            have h16eq : (1 : BitVec 64) * 16 = 16#64 := rfl
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                rw [h16eq]
                refine hSub _ _ _ _ ⟨w0', wa, _, hR0_1, hRA_1, hSlot1_1,
                  fun w1' m2 hwf1 hSubEnc hm2 => ?_⟩
                have hR1_2 : Fb64Reads m2 (workPtr + 16#64) w1' := fb64WordAt_reads hm2 hwf1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    rw [h16eq]
                    refine hSgn _ _ _ _ ⟨w1', _, hR1_2, hm2, fun s1 _ hPos1 _ => ?_⟩
                    have hArr2 : (Fb64WordAt aPtr wa ⋆
                        Slvs2Fb64ArrayAt workPtr [w0', w1'] ⋆ R) m2 := by
                      simp only [Slvs2Fb64ArrayAt]; fperm hm2
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          exact hQ 0#64 [w0', w1'] m2 (Or.inl rfl) rfl hArr2
                            (fun h => absurd h (by decide))
                      · ftactic =>
                          have hs1Eq : s1 = 1#64 := hc
                          have hSubPos : ∀ x : CReal, wa.Encloses x → (0 : CReal) < 1 - x :=
                            fun x hx => hPos1 hs1Eq (1 - x) (hSubEnc 1 x hOneEnc hx)
                          have hR0_2 : Fb64Reads m2 workPtr w0' :=
                            fb64WordAt_reads (by fperm hm2) hwf0
                          have hRA_2 : Fb64Reads m2 aPtr wa :=
                            fb64WordAt_reads (by fperm hm2) hWfA
                          have hSlot1_2 : (Fb64Slot (workPtr + 16#64) ⋆
                              (Fb64WordAt workPtr w0' ⋆ Fb64WordAt aPtr wa ⋆ R)) m2 :=
                            fb64WordAt_to_slot (by fperm hm2)
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          rw [h16eq]
                          refine hAdd _ _ _ _ ⟨w0', wa, _, hR0_2, hRA_2, hSlot1_2,
                            fun w1'' m3 hwf1'' hAddEnc hm3 => ?_⟩
                          have hR1_3 : Fb64Reads m3 (workPtr + 16#64) w1'' :=
                            fb64WordAt_reads hm3 hwf1''
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]
                              rw [h16eq]
                              refine hSgn _ _ _ _ ⟨w1'', _, hR1_3, hm3, fun s2 _ hPos2 _ => ?_⟩
                              have hArr3 : (Fb64WordAt aPtr wa ⋆
                                  Slvs2Fb64ArrayAt workPtr [w0', w1''] ⋆ R) m3 := by
                                simp only [Slvs2Fb64ArrayAt]; fperm hm3
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    exact hQ 0#64 [w0', w1''] m3 (Or.inl rfl) rfl hArr3
                                      (fun h => absurd h (by decide))
                                · tactic =>
                                    have hs2Eq : s2 = 1#64 := hc
                                    have hAddPos : ∀ x : CReal, wa.Encloses x →
                                        (0 : CReal) < 1 + x :=
                                      fun x hx => hPos2 hs2Eq (1 + x) (hAddEnc 1 x hOneEnc hx)
                                    have hS := slvs2_ball_abs_lt_one_sound hSubPos hAddPos
                                    exact hQ 1#64 [w0', w1''] m3 (Or.inr rfl) rfl hArr3
                                      (fun _ => ⟨hfin, hS.1, hS.2.1, hS.2.2⟩)

end

#assert_std3 slvs2_ball_err_from_abs_wp
#assert_std3 slvs2_ball_pack_signed_wp
#assert_std3 slvs2_ball_from_i64_wp
#assert_std3 slvs2_ball_unit_interval_wp
#assert_std3 slvs2_ball_mid_lt_pow2_wp
#assert_std3 slvs2_ball_rad_lt_pow2_wp
#assert_std3 slvs2_ball_mid_floor_i64_wp
#assert_std3 slvs2_ball_abs_lt_one_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2TrigBaseWp
