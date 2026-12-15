/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2TrigMath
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
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2CheckAtanAsinWp`: FrameCalc V2.10 WPs for `atan`, `asin`, `hull`, `acos`

Verifies functions `31`–`37` of `slvs2_krawczyk_checker.h` (`<= std3`, `0 sorry`, FrameCalc V2.10):
1. `slvs2_ball_atan_halve4` (4-fold half-angle reduction)
2. `slvs2_ball_atan_taylor` (10-term alternating Leibniz `atan` Taylor + `×16`)
3. `slvs2_ball_atan_point`
4. `slvs2_ball_asin_point`
5. `slvs2_ball_hull`
6. `slvs2_ball_asin` (monotone endpoint-hull enclosure with strict `|a| < 1` guard)
7. `slvs2_ball_acos` (`[pi/2] - asin([a])` using 59-bit Machin-certified `pi/2`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2AtanAsinWp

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

/-! ## 1. Auxiliary Helpers (`iterHalve`, `f64` constants, `cAtanSumC` step, array unfoldings) -/

private noncomputable def iterHalve : Nat → CReal → CReal
  | 0, t => t
  | n + 1, t => slvs2AtanHalve (iterHalve n t)

private theorem f64_one_aa :
    f64BitsIsFinite (4607182418800017408 : BitVec 64) = true ∧
    f64BitsToRat (4607182418800017408 : BitVec 64) = 1 := by
  refine ⟨by decide, ?_⟩
  unfold f64BitsToRat f64SignBit f64ExpBits f64FracBits dyadicVal
  have h1 : ((4607182418800017408 : BitVec 64) >>> 63 != 0#64) = false := by decide
  have h3 : (((4607182418800017408 : BitVec 64) &&& 0xFFFFFFFFFFFFF#64).toNat) = 0 := by decide
  have h4 : (((4607182418800017408 : BitVec 64) >>> 52) &&& 0x7FF#64).toNat = 1023 := by decide
  simp only [h1, h3, h4, Bool.false_eq_true, ↓reduceIte]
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

private theorem f64_half_aa :
    f64BitsIsFinite (4602678819172646912 : BitVec 64) = true ∧
    f64BitsToRat (4602678819172646912 : BitVec 64) = 1 / 2 := by
  refine ⟨by decide, ?_⟩
  unfold f64BitsToRat f64SignBit f64ExpBits f64FracBits dyadicVal
  have h1 : ((4602678819172646912 : BitVec 64) >>> 63 != 0#64) = false := by decide
  have h3 : (((4602678819172646912 : BitVec 64) &&& 0xFFFFFFFFFFFFF#64).toNat) = 0 := by decide
  have h4 : (((4602678819172646912 : BitVec 64) >>> 52) &&& 0x7FF#64).toNat = 1022 := by decide
  simp only [h1, h4, Bool.false_eq_true, ↓reduceIte]
  rw [h3]
  have hneg : ¬ (0 : Int) ≤ Int.ofNat 1022 - 1075 := by decide
  rw [ite_eq_right hneg]
  have h53 : (-(Int.ofNat 1022 - 1075)).toNat = 53 := by decide
  have h152 : (1 <<< 52 + 0 : Nat) = 2 ^ 52 := by decide
  rw [h53]
  change (Int.ofNat (1 <<< 52 + 0) : Rat) / (2 : Rat) ^ 53 = 1 / 2
  have hpow52 : (Int.ofNat (2 ^ 52) : Rat) = (2 : Rat) ^ 52 := by
    rw [Int.ofNat_eq_natCast, Rat.intCast_natCast, Rat.natCast_pow]; rfl
  have h53e : (2 : Rat) ^ 53 = (2 : Rat) ^ 52 * 2 := Rat.pow_succ 2 52
  rw [h152, hpow52, h53e]
  have hpos : (0 : Rat) < (2 : Rat) ^ 52 := Rat.pow_pos (by decide)
  rw [Rat.div_def, Rat.inv_mul_rev, Rat.mul_comm ((2 : Rat)⁻¹), ← Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos), Rat.one_mul, Rat.div_def, Rat.one_mul]

private theorem cPow_odd_mul_sq (t : CReal) (k : Nat) (hk : 1 ≤ k) :
    cPow t (2 * k - 1) * (t * t) = cPow t (2 * k + 1) := by
  have heq : 2 * k + 1 = (2 * k - 1) + 1 + 1 := by omega
  rw [heq]
  change cPow t (2 * k - 1) * (t * t) = t * (t * cPow t (2 * k - 1))
  grind

private theorem cAtanSumC_one (t : CReal) : cAtanSumC t 1 = t := by
  change (0 : CReal) + (if 0 % 2 = 1 then (-1 : CReal) else 1) * (t * 1) /
    CReal.ofRat ((1 : Nat) : Rat) = t
  rw [show ((1 : Nat) : Rat) = 1 from rfl, CReal.ofRat_one]
  simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte]
  rw [CReal.div_eq_mul_inv, CReal.inv_one]; grind

private theorem cAtanSumC_succ_odd (t : CReal) (k : Nat) (hodd : k % 2 = 1) :
    cAtanSumC t k - cPow t (2 * k + 1) * (CReal.ofRat ((2 * k + 1 : Nat) : Rat))⁻¹ =
    cAtanSumC t (k + 1) := by
  change _ = cAtanSumC t k +
    (if k % 2 = 1 then (-1 : CReal) else 1) * cPow t (2 * k + 1) /
      CReal.ofRat ((2 * k + 1 : Nat) : Rat)
  simp only [hodd, ↓reduceIte, CReal.div_eq_mul_inv]; grind

private theorem cAtanSumC_succ_even (t : CReal) (k : Nat) (hev : k % 2 = 0) :
    cAtanSumC t k + cPow t (2 * k + 1) * (CReal.ofRat ((2 * k + 1 : Nat) : Rat))⁻¹ =
    cAtanSumC t (k + 1) := by
  change _ = cAtanSumC t k +
    (if k % 2 = 1 then (-1 : CReal) else 1) * cPow t (2 * k + 1) /
      CReal.ofRat ((2 * k + 1 : Nat) : Rat)
  have hne : ¬ k % 2 = 1 := by omega
  simp only [hne, ↓reduceIte, CReal.div_eq_mul_inv]; grind

private theorem bv64_and1_odd_aa {k : BitVec 64} (hne : k &&& 1#64 ≠ 0#64) : k.toNat % 2 = 1 := by
  have h : (k &&& 1#64).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod] at h
  omega

private theorem bv64_and1_even_aa {k : BitVec 64} (heq : k &&& 1#64 = 0#64) : k.toNat % 2 = 0 := by
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod] at h
  exact h

private theorem fb64_arr7_unfold (p : BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : Fb64Word) :
    Slvs2Fb64ArrayAt p [a0, a1, a2, a3, a4, a5, a6] =
      (Fb64WordAt p a0 ⋆ Fb64WordAt (p + 16#64) a1 ⋆ Fb64WordAt (p + 32#64) a2 ⋆
       Fb64WordAt (p + 48#64) a3 ⋆ Fb64WordAt (p + 64#64) a4 ⋆
       Fb64WordAt (p + 80#64) a5 ⋆ Fb64WordAt (p + 96#64) a6) := by
  funext m; simp only [Slvs2Fb64ArrayAt, BitVec.add_assoc]
  have h1 : (16#64 : BitVec 64) + 16#64 = 32#64 := rfl
  have h2 : (16#64 : BitVec 64) + 32#64 = 48#64 := rfl
  have h3 : (16#64 : BitVec 64) + 48#64 = 64#64 := rfl
  have h4 : (16#64 : BitVec 64) + 64#64 = 80#64 := rfl
  have h5 : (16#64 : BitVec 64) + 80#64 = 96#64 := rfl
  rw [h1, h2, h3, h4, h5]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem fb64_arr4_unfold (p : BitVec 64) (a0 a1 a2 a3 : Fb64Word) :
    Slvs2Fb64ArrayAt p [a0, a1, a2, a3] =
      (Fb64WordAt p a0 ⋆ Fb64WordAt (p + 16#64) a1 ⋆ Fb64WordAt (p + 32#64) a2 ⋆
       Fb64WordAt (p + 48#64) a3) := by
  funext m; simp only [Slvs2Fb64ArrayAt, BitVec.add_assoc]
  have h1 : (16#64 : BitVec 64) + 16#64 = 32#64 := rfl
  have h2 : (16#64 : BitVec 64) + 32#64 = 48#64 := rfl
  rw [h1, h2]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem fb64_exp_bd_aa {w : Fb64Word} (hwf : w.Wf) (hfin : w.rad_m ≠ fb64IndetRad) :
    Int.ofNat (w.exp.signExtend 64).toInt.natAbs ≤ 2 ^ 40 ∧
    (w.exp.signExtend 64).toInt = w.exp.toInt := by
  have hF := hwf.resolve_left hfin
  have hse : (w.exp.signExtend 64).toInt = w.exp.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have he : w.exp.toInt.natAbs ≤ 2 ^ 29 := by
    have h := hF.2.2; unfold fb64MaxExp at h
    have h1 : (1 <<< 29 : Int) = 2 ^ 29 := by decide
    rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
  exact ⟨by rw [hse]; simp only [Int.ofNat_eq_natCast]; omega, hse⟩

private theorem bv32_sw64_aa (r : BitVec 32) : (r.setWidth 64).toNat = r.toNat := by
  have hr := r.isLt
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem mem_cast_of_aa {Q P : Mem 64 → Prop} {m1 m2 : Mem 64}
    (_hsrc : Q m1) (h : P m1) (heq : m1 = m2 := by rfl) : P m2 := heq ▸ h

private theorem wp_join0_unit_aa {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hbody : ∀ J : Cont [], wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m)
    (hentry : ∀ J : Cont [], wp Γ Q X (Expr.jump J ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join_state0 (α := Unit) (Inv := fun _ m' => m' = m)
    (fun J _ _ hEq => hEq ▸ hbody J)
    (fun J hJ => hentry J (hJ () m rfl))

private theorem mul16_0 : (0 : BitVec 64) * 16 = 0#64 := rfl
private theorem mul16_1 : (1 : BitVec 64) * 16 = 16#64 := rfl
private theorem mul16_2 : (2 : BitVec 64) * 16 = 32#64 := rfl
private theorem mul16_3 : (3 : BitVec 64) * 16 = 48#64 := rfl
private theorem mul16_4 : (4 : BitVec 64) * 16 = 64#64 := rfl
private theorem mul16_5 : (5 : BitVec 64) * 16 = 80#64 := rfl
private theorem mul16_6 : (6 : BitVec 64) * 16 = 96#64 := rfl

/-! ## 2. WPs for Functions `31`–`37` -/

public section

/-- WP for `slvs2_ball_atan_halve4` (fn 31): 4-fold half-angle reduction. -/
theorem slvs2_ball_atan_halve4_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hSqr : Γ.Has "brep_fb64_sqr" brepFb64SqrSpec)
    (hInv : Γ.Has "slvs_ball_inv" slvs2BallInvSpec)
    (hSqrt : Γ.Has "slvs_ball_sqrt" slvs2BallSqrtSpec) :
    ∀ xs m Q X, slvs2BallAtanHalve4Spec xs m Q X →
      Func.wp Γ slvs2_ball_atan_halve4.body xs m Q X := by
  dsimp [slvs2_ball_atan_halve4]
  rintro ⟨resPtr, xPtr, wPtr, ⟨⟩⟩ m Q X ⟨wx, wks, R, hWfX, hLen, hMem, hQ⟩
  rcases wks with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hLen
  rw [fb64_arr7_unfold] at hMem
  have hzAdd : wPtr + (0 : BitVec 64) * 16 = wPtr := by rw [mul16_0, BitVec.add_zero]
  have hInitSlot : (Fb64Slot wPtr ⋆ Fb64WordAt xPtr wx ⋆
      (Fb64Slot resPtr ⋆ Fb64WordAt (wPtr + 16#64) w1 ⋆ Fb64WordAt (wPtr + 32#64) w2 ⋆
       Fb64WordAt (wPtr + 48#64) w3 ⋆ Fb64WordAt (wPtr + 64#64) w4 ⋆
       Fb64WordAt (wPtr + 80#64) w5 ⋆ Fb64WordAt (wPtr + 96#64) w6 ⋆ R)) m := by
    have h := fb64WordAt_to_slot (by fperm hMem : (Fb64WordAt wPtr w0 ⋆ _) m)
    fperm h
  obtain ⟨l0, o0, l1, o1, l2, o2, hm1⟩ := fb64Slot_copy hInitSlot
  unfold Func.wp slvs2_ball_atan_halve4_body
  sym => fsteps_nogrp; ftactic =>
  rw [hzAdd]; refine ⟨_, l0, o0, ?_⟩; sym => fsteps_nogrp; ftactic =>
  rw [hzAdd]; refine ⟨_, l1, o1, ?_⟩; sym => fsteps_nogrp; ftactic =>
  rw [hzAdd]; refine ⟨_, l2, o2, ?_⟩; dsimp only
  floop_inv
    (inv := fun (step, ()) ml =>
      step.toNat ≤ 4 ∧
      ∃ (a0 a1 a2 a3 a4 a5 a6 : Fb64Word),
        a0.Wf ∧
        (∀ t : CReal, wx.Encloses t → a0.Encloses (iterHalve step.toNat t)) ∧
        (Fb64Slot resPtr ⋆ Fb64WordAt xPtr wx ⋆
          Fb64WordAt wPtr a0 ⋆ Fb64WordAt (wPtr + 16#64) a1 ⋆ Fb64WordAt (wPtr + 32#64) a2 ⋆
          Fb64WordAt (wPtr + 48#64) a3 ⋆ Fb64WordAt (wPtr + 64#64) a4 ⋆
          Fb64WordAt (wPtr + 80#64) a5 ⋆ Fb64WordAt (wPtr + 96#64) a6 ⋆ R) ml)
    (μ := fun (step, ()) => 4 - step.toNat)
  · fjump
    refine ⟨by decide, wx, w1, w2, w3, w4, w5, w6, hWfX, fun t ht => ht,
      mem_cast_of_aa hm1 (by fperm hm1)⟩
  · rename_i ih hStepLe a0 a1 a2 a3 a4 a5 a6 hwf0 h0Enc hml
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hLt : step.toNat < 4 := by
            have h : step < (4 : BitVec 64) := by assumption
            rw [BitVec.lt_def] at h
            have h4 : (4 : BitVec 64).toNat = 4 := rfl
            omega
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1]
          refine hSqr _ _ _ _ ⟨a0, _, fb64WordAt_reads (by fperm hml) hwf0,
            fb64WordAt_to_slot (by fperm hml), fun b1 m1 hwf1 h1Enc hm1' => ?_⟩
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_2]
          refine hFromF64 _ _ _ _ ⟨_, fb64WordAt_to_slot (by fperm hm1'),
            fun b2 m2 hwf2 h2F _ hm2' => ?_⟩
          have hOneEnc : b2.Encloses 1 := by
            have h := h2F f64_one_aa.1; rwa [f64_one_aa.2, CReal.ofRat_one] at h
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_3, mul16_2, mul16_1]
          refine hAdd _ _ _ _ ⟨b2, b1, _, fb64WordAt_reads hm2' hwf2,
            fb64WordAt_reads (by fperm hm2') hwf1, fb64WordAt_to_slot (by fperm hm2'),
            fun b3 m3 hwf3 h3Enc hm3' => ?_⟩
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_4, mul16_3]
          refine hSqrt _ _ _ _ ⟨b3, _, fb64WordAt_reads hm3' hwf3,
            fb64WordAt_to_slot (by fperm hm3'), fun b4 m4 hwf4 _ h4Enc hm4' => ?_⟩
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_5, mul16_2, mul16_4]
          refine hAdd _ _ _ _ ⟨b2, b4, _, fb64WordAt_reads (by fperm hm4') hwf2,
            fb64WordAt_reads hm4' hwf4, fb64WordAt_to_slot (by fperm hm4'),
            fun b5 m5 hwf5 h5Enc hm5' => ?_⟩
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_6, mul16_5]
          refine hInv _ _ _ _ ⟨b5, _, fb64WordAt_reads hm5' hwf5,
            fb64WordAt_to_slot (by fperm hm5'), fun b6 m6 hwf6 _ h6Enc hm6' => ?_⟩
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_6]
          refine hMul _ _ _ _ ⟨a0, b6, _, fb64WordAt_reads (by fperm hm6') hwf0,
            fb64WordAt_reads hm6' hwf6, fb64WordAt_to_slot (by fperm hm6'),
            fun b0 m7 hwf0' h0'Enc hm7' => ?_⟩
          have hNextEnc : ∀ t : CReal, wx.Encloses t →
              b0.Encloses (iterHalve (step.toNat + 1) t) := by
            intro t ht
            let v := iterHalve step.toNat t
            have hv : a0.Encloses v := h0Enc t ht
            have hsq : b1.Encloses (v * v) := h1Enc v hv
            have h1pv : b3.Encloses (1 + v * v) := h3Enc 1 (v * v) hOneEnc hsq
            have h1pvNN : (0 : CReal) ≤ 1 + v * v := by
              have := CReal.sq_nonneg v; grind
            have hsqt : b4.Encloses (cSqrt (1 + v * v)) := h4Enc (1 + v * v) h1pv h1pvNN
            have hden : b5.Encloses (1 + cSqrt (1 + v * v)) := h5Enc 1 _ hOneEnc hsqt
            have hdenNe : 1 + cSqrt (1 + v * v) ≠ 0 := by
              have := cSqrt_nonneg (1 + v * v); grind
            have hinv := h6Enc _ hden hdenNe
            change b0.Encloses (slvs2AtanHalve v)
            unfold slvs2AtanHalve
            rw [CReal.div_eq_mul_inv]
            exact h0'Enc v _ hv hinv
          have hR0_7 := fb64WordAt_reads hm7' hwf0'
          sym => fsteps_nogrp; ftactic =>
          rw [hzAdd]; refine ⟨_, hR0_7.2.1, ?_⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine hIndet _ _ _ _ ⟨_, by fperm hm7', fun wRes m8 hwfR hRE hm8 => ?_⟩
                refine hQ wRes [b0, b1, b2, b3, b4, b5, b6] m8 hwfR rfl (fun t _ => hRE _) ?_
                rw [fb64_arr7_unfold]; fperm hm8
            · tactic =>
                have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                rw [show (step + 1 : BitVec 64).toNat = step.toNat + 1 from hs1]; omega
            · tactic =>
                have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                refine ⟨by rw [show (step + 1 : BitVec 64).toNat = step.toNat + 1 from hs1]; omega,
                  b0, b1, b2, b3, b4, b5, b6, hwf0',
                  by rw [show (step + 1 : BitVec 64).toNat = step.toNat + 1 from hs1]
                     exact hNextEnc,
                  by fperm hm7'⟩
      · ftactic =>
          have hs4 : step.toNat = 4 := by
            have hnot : ¬ step < (4 : BitVec 64) := by assumption
            rw [BitVec.lt_def] at hnot
            have h4 : (4 : BitVec 64).toNat = 4 := rfl
            omega
          rw [hs4] at h0Enc
          obtain ⟨l3, o3, l4, o4, l5, o5, hmFin⟩ := fb64Slot_copy (by fperm hml :
            (Fb64Slot resPtr ⋆ Fb64WordAt wPtr a0 ⋆ _) _)
          rw [hzAdd]; refine ⟨_, l3, o3, ?_⟩; sym => fsteps_nogrp; ftactic =>
          rw [hzAdd]; refine ⟨_, l4, o4, ?_⟩; sym => fsteps_nogrp; ftactic =>
          rw [hzAdd]; refine ⟨_, l5, o5, ?_⟩
          refine hQ a0 [a0, a1, a2, a3, a4, a5, a6] _ hwf0 rfl h0Enc ?_
          rw [fb64_arr7_unfold]; exact mem_cast_of_aa hmFin (by fperm hmFin)

/-- WP for `slvs2_ball_atan_taylor` (fn 32): 10-term alternating Leibniz `atan` Taylor + `×16`. -/
theorem slvs2_ball_atan_taylor_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hSqr : Γ.Has "brep_fb64_sqr" brepFb64SqrSpec)
    (hInv : Γ.Has "slvs_ball_inv" slvs2BallInvSpec)
    (hFromI64 : Γ.Has "slvs2_ball_from_i64" slvs2BallFromI64Spec)
    (hErr : Γ.Has "slvs2_ball_err_from_abs" slvs2BallErrFromAbsSpec) :
    ∀ xs m Q X, slvs2BallAtanTaylorSpec xs m Q X →
      Func.wp Γ slvs2_ball_atan_taylor.body xs m Q X := by
  dsimp [slvs2_ball_atan_taylor]
  rintro ⟨resPtr, wInPtr, wPtr, ⟨⟩⟩ m Q X ⟨ww, wks, R, hWfW, hLen, hMem, hQ⟩
  rcases wks with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hLen
  rw [fb64_arr7_unfold] at hMem
  unfold Func.wp slvs2_ball_atan_taylor_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hFromF64 _ _ _ _ ⟨_, fb64WordAt_to_slot (by fperm hMem),
    fun b0 m1 hwf0 h0F _ hm1 => ?_⟩
  have hHalfEnc : b0.Encloses (CReal.ofRat (1 / 2)) := by
    have h := h0F f64_half_aa.1; rwa [f64_half_aa.2] at h
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1]
  refine hSub _ _ _ _ ⟨b0, ww, _, fb64WordAt_reads hm1 hwf0,
    fb64WordAt_reads (by fperm hm1) hWfW, fb64WordAt_to_slot (by fperm hm1),
    fun b1 m2 hwf1 h1Enc hm2 => ?_⟩
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_2]
  refine hAdd _ _ _ _ ⟨b0, ww, _, fb64WordAt_reads (by fperm hm2) hwf0,
    fb64WordAt_reads (by fperm hm2) hWfW, fb64WordAt_to_slot (by fperm hm2),
    fun b2 m3 hwf2 h2Enc hm3 => ?_⟩
  have hIndetExit : wp Γ Q X (Expr.call (as := [i64]) (bs := []) "brep_fb64_set_indet"
      (Arg.var resPtr, PUnit.unit) fun _ => Expr.ret (rs := []) PUnit.unit) m3 := by
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hIndet _ _ _ _ ⟨_, by fperm hm3, fun wRes m4 hwfR hRE hm4 => ?_⟩
    refine hQ wRes [b0, b1, b2, w3, w4, w5, w6] m4 hwfR rfl (fun t _ => hRE _) ?_
    rw [fb64_arr7_unfold]; fperm hm4
  dsimp only
  refine wp_join0_unit_aa (fun _ => hIndetExit) (fun J0 hJ0 => ?_)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1]
  refine hSgn _ _ _ _ ⟨b1, _, fb64WordAt_reads (by fperm hm3) hwf1, hm3,
    fun s1 _ hPos1 _ => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact hJ0
    · ftactic =>
        have hs1 : s1 = 1#64 := hc
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_2]
        refine hSgn _ _ _ _ ⟨b2, _, fb64WordAt_reads hm3 hwf2, hm3, fun s2 _ hPos2 _ => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact hJ0
          · ftactic =>
              have hs2 : s2 = 1#64 := hc
              have hInHalf : ∀ t : CReal, ww.Encloses t →
                  CReal.ofRat (-(1 / 2)) ≤ t ∧ t ≤ CReal.ofRat (1 / 2) := by
                intro t ht
                have hp1 := hPos1 hs1 _ (h1Enc _ _ hHalfEnc ht)
                have hp2 := hPos2 hs2 _ (h2Enc _ _ hHalfEnc ht)
                rw [CReal.ofRat_neg]; exact ⟨by grind, by grind⟩
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hSqr _ _ _ _ ⟨ww, _, fb64WordAt_reads (by fperm hm3) hWfW,
                fb64WordAt_to_slot (by fperm hm3), fun bw2 m4 hwfW2 hW2Enc hm4 => ?_⟩
              have hCp1 : (Fb64Slot (wPtr + 16#64) ⋆ Fb64WordAt wInPtr ww ⋆
                  (Fb64Slot resPtr ⋆ Fb64WordAt wPtr bw2 ⋆ Fb64WordAt (wPtr + 32#64) b2 ⋆
                   Fb64WordAt (wPtr + 48#64) w3 ⋆ Fb64WordAt (wPtr + 64#64) w4 ⋆
                   Fb64WordAt (wPtr + 80#64) w5 ⋆ Fb64WordAt (wPtr + 96#64) w6 ⋆ R)) m4 := by
                have h := fb64WordAt_to_slot (by fperm hm4 :
                  (Fb64WordAt (wPtr + 16#64) b1 ⋆ _) m4)
                fperm h
              obtain ⟨l0, o0, l1, o1, l2, o2, hm5⟩ := fb64Slot_copy hCp1
              let m5 := storeMem (storeMem (storeMem m4 i64 (wPtr + 16#64) ww.mid_m)
                i32 (wPtr + 16#64 + 8#64) ww.rad_m) i32 (wPtr + 16#64 + 12#64) ww.exp
              have hCp2 : (Fb64Slot (wPtr + 32#64) ⋆ Fb64WordAt wInPtr ww ⋆
                  (Fb64Slot resPtr ⋆ Fb64WordAt wPtr bw2 ⋆ Fb64WordAt (wPtr + 16#64) ww ⋆
                   Fb64WordAt (wPtr + 48#64) w3 ⋆ Fb64WordAt (wPtr + 64#64) w4 ⋆
                   Fb64WordAt (wPtr + 80#64) w5 ⋆ Fb64WordAt (wPtr + 96#64) w6 ⋆ R)) m5 := by
                have h := fb64WordAt_to_slot (by fperm hm5 :
                  (Fb64WordAt (wPtr + 32#64) b2 ⋆ _) m5)
                fperm h
              obtain ⟨l3, o3, l4, o4, l5, o5, hm6⟩ := fb64Slot_copy hCp2
              sym => fsteps_nogrp; ftactic =>
              rw [mul16_1]; refine ⟨_, l0, o0, ?_⟩; sym => fsteps_nogrp; ftactic =>
              rw [mul16_1]; refine ⟨_, l1, o1, ?_⟩; sym => fsteps_nogrp; ftactic =>
              rw [mul16_1]; refine ⟨_, l2, o2, ?_⟩; sym => fsteps_nogrp; ftactic =>
              rw [mul16_2]; refine ⟨_, l3, o3, ?_⟩; sym => fsteps_nogrp; ftactic =>
              rw [mul16_2]; refine ⟨_, l4, o4, ?_⟩; sym => fsteps_nogrp; ftactic =>
              rw [mul16_2]; refine ⟨_, l5, o5, ?_⟩; dsimp only
              floop_inv
                (inv := fun (k, ()) ml =>
                  1 ≤ k.toNat ∧ k.toNat ≤ 10 ∧
                  ∃ (a1 a2 a3 a4 a5 a6 : Fb64Word),
                    a1.Wf ∧ a2.Wf ∧
                    (∀ t : CReal, ww.Encloses t →
                      a1.Encloses (cAtanSumC t k.toNat) ∧
                      a2.Encloses (cPow t (2 * k.toNat - 1))) ∧
                    (Fb64Slot resPtr ⋆ Fb64WordAt wInPtr ww ⋆
                      Fb64WordAt wPtr bw2 ⋆ Fb64WordAt (wPtr + 16#64) a1 ⋆
                      Fb64WordAt (wPtr + 32#64) a2 ⋆ Fb64WordAt (wPtr + 48#64) a3 ⋆
                      Fb64WordAt (wPtr + 64#64) a4 ⋆ Fb64WordAt (wPtr + 80#64) a5 ⋆
                      Fb64WordAt (wPtr + 96#64) a6 ⋆ R) ml)
                (μ := fun (k, ()) => 10 - k.toNat)
              · fjump
                refine ⟨by decide, by decide, ww, ww, w3, w4, w5, w6, hWfW, hWfW,
                  fun t ht => ?_, mem_cast_of_aa hm6 (by fperm hm6)⟩
                rw [show (1 : BitVec 64).toNat = 1 from rfl, cAtanSumC_one,
                  show 2 * 1 - 1 = 1 by decide]
                exact ⟨ht, by change ww.Encloses (t * 1); rwa [CReal.mul_one]⟩
              · rename_i ih hkGe hkLe a1 a2 a3 a4 a5 a6 hwfA1 hwfA2 hLoopEnc hml
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hkLt : k.toNat < 10 := by
                        have h : k < (10 : BitVec 64) := by assumption
                        rw [BitVec.lt_def] at h
                        have h10 : (10 : BitVec 64).toNat = 10 := rfl
                        omega
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      rw [mul16_3, mul16_2]
                      refine hMul _ _ _ _ ⟨a2, bw2, _, fb64WordAt_reads (by fperm hml) hwfA2,
                        fb64WordAt_reads (by fperm hml) hwfW2,
                        fb64WordAt_to_slot (by fperm hml), fun b3 m7 hwf3 h3Enc hm7 => ?_⟩
                      have hCp3 : (Fb64Slot (wPtr + 32#64) ⋆ Fb64WordAt (wPtr + 48#64) b3 ⋆
                          (Fb64Slot resPtr ⋆ Fb64WordAt wInPtr ww ⋆ Fb64WordAt wPtr bw2 ⋆
                           Fb64WordAt (wPtr + 16#64) a1 ⋆ Fb64WordAt (wPtr + 64#64) a4 ⋆
                           Fb64WordAt (wPtr + 80#64) a5 ⋆ Fb64WordAt (wPtr + 96#64) a6 ⋆ R))
                          m7 := by
                        have h := fb64WordAt_to_slot (by fperm hm7 :
                          (Fb64WordAt (wPtr + 32#64) a2 ⋆ _) m7)
                        fperm h
                      obtain ⟨l6, o6, l7, o7, l8, o8, hm8⟩ := fb64Slot_copy hCp3
                      sym => fsteps_nogrp; ftactic =>
                      rw [mul16_2, mul16_3]; refine ⟨_, l6, o6, ?_⟩; sym => fsteps_nogrp; ftactic =>
                      rw [mul16_2, mul16_3]; refine ⟨_, l7, o7, ?_⟩; sym => fsteps_nogrp; ftactic =>
                      rw [mul16_2, mul16_3]; refine ⟨_, l8, o8, ?_⟩
                      have hDenInt : ((2 : BitVec 64) * k + 1).toInt =
                          Int.ofNat (2 * k.toNat + 1) := by
                        have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
                        have h2k : ((2 : BitVec 64) * k).toNat = 2 * k.toNat := by
                          rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have hN : ((2 : BitVec 64) * k + 1).toNat = 2 * k.toNat + 1 := by
                          rw [BitVec.toNat_add, h2k, show (1 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        rw [BitVec.toInt_eq_toNat_cond, hN]
                        simp only [show 2 * (2 * k.toNat + 1) < 2 ^ 64 by omega,
                          ↓reduceIte, Int.ofNat_eq_natCast]
                      have hDenNe : CReal.ofRat ((2 * k.toNat + 1 : Nat) : Rat) ≠ 0 := by
                        have h : (0 : CReal) < CReal.ofRat ((2 * k.toNat + 1 : Nat) : Rat) :=
                          (CReal.ofRat_lt_iff 0 _).mpr (Rat.natCast_pos.mpr (by omega))
                        exact h.2.symm
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_4]
                      refine hFromI64 _ _ _ _ ⟨_,
                        fb64WordAt_to_slot (mem_cast_of_aa hm8 (by fperm hm8)),
                        fun b4 m9 hwf4 h4Enc hm9 => ?_⟩
                      rw [hDenInt, Int.ofNat_eq_natCast, Rat.intCast_natCast] at h4Enc
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_5, mul16_4]
                      refine hInv _ _ _ _ ⟨b4, _, fb64WordAt_reads hm9 hwf4,
                        fb64WordAt_to_slot (by fperm hm9), fun b5 m10 hwf5 _ h5Enc hm10 => ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      rw [mul16_6, mul16_2, mul16_5]
                      refine hMul _ _ _ _ ⟨b3, b5, _, fb64WordAt_reads (by fperm hm10) hwf3,
                        fb64WordAt_reads hm10 hwf5, fb64WordAt_to_slot (by fperm hm10),
                        fun b6 m11 hwf6 h6Enc hm11 => ?_⟩
                      have hNextPow : ∀ t : CReal, ww.Encloses t →
                          b3.Encloses (cPow t (2 * k.toNat + 1)) := by
                        intro t ht
                        rw [← cPow_odd_mul_sq t k.toNat hkGe]
                        exact h3Enc _ _ (hLoopEnc t ht).2 (hW2Enc t ht)
                      have hTermEnc : ∀ t : CReal, ww.Encloses t →
                          b6.Encloses (cPow t (2 * k.toNat + 1) *
                            (CReal.ofRat ((2 * k.toNat + 1 : Nat) : Rat))⁻¹) :=
                        fun t ht => h6Enc _ _ (hNextPow t ht) (h5Enc _ h4Enc hDenNe)
                      have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      dsimp only
                      refine wp_join_state0 (α := Fb64Word)
                        (Inv := fun a1' m12 =>
                          a1'.Wf ∧ (∀ t : CReal, ww.Encloses t →
                            a1'.Encloses (cAtanSumC t (k.toNat + 1))) ∧
                          (Fb64Slot resPtr ⋆ Fb64WordAt wInPtr ww ⋆ Fb64WordAt wPtr bw2 ⋆
                            Fb64WordAt (wPtr + 16#64) a1' ⋆ Fb64WordAt (wPtr + 32#64) b3 ⋆
                            Fb64WordAt (wPtr + 48#64) b3 ⋆ Fb64WordAt (wPtr + 64#64) b4 ⋆
                            Fb64WordAt (wPtr + 80#64) b5 ⋆ Fb64WordAt (wPtr + 96#64) b6 ⋆ R)
                            m12)
                        (fun _ a1' m12 ⟨hwfA1', hSum', hm12⟩ =>
                          ih (k + 1#64, ()) m12 (by rw [hk1]; omega)
                            ⟨by rw [hk1]; omega, by rw [hk1]; omega,
                              a1', b3, b3, b4, b5, b6, hwfA1', hwf3,
                              fun t ht => by
                                rw [hk1, show 2 * (k.toNat + 1) - 1 = 2 * k.toNat + 1 by omega]
                                exact ⟨hSum' t ht, hNextPow t ht⟩,
                              hm12⟩)
                        (fun Jm hJm => ?_)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hodd := bv64_and1_odd_aa hc
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                            rw [mul16_1, mul16_6]
                            refine hSub _ _ _ _ ⟨a1, b6, _,
                              fb64WordAt_reads (by fperm hm11) hwfA1,
                              fb64WordAt_reads hm11 hwf6,
                              fb64WordAt_to_slot (by fperm hm11),
                              fun a1' m12 hwfA1' hA1' hm12 => ?_⟩
                            refine hJm a1' m12 ⟨hwfA1', fun t ht => ?_, by fperm hm12⟩
                            rw [← cAtanSumC_succ_odd t k.toNat hodd]
                            exact hA1' _ _ (hLoopEnc t ht).1 (hTermEnc t ht)
                        · ftactic =>
                            have hev := bv64_and1_even_aa hc
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                            rw [mul16_1, mul16_6]
                            refine hAdd _ _ _ _ ⟨a1, b6, _,
                              fb64WordAt_reads (by fperm hm11) hwfA1,
                              fb64WordAt_reads hm11 hwf6,
                              fb64WordAt_to_slot (by fperm hm11),
                              fun a1' m12 hwfA1' hA1' hm12 => ?_⟩
                            refine hJm a1' m12 ⟨hwfA1', fun t ht => ?_, by fperm hm12⟩
                            rw [← cAtanSumC_succ_even t k.toNat hev]
                            exact hA1' _ _ (hLoopEnc t ht).1 (hTermEnc t ht)
                  · ftactic =>
                      have hk10 : k.toNat = 10 := by
                        have hnot : ¬ k < (10 : BitVec 64) := by assumption
                        rw [BitVec.lt_def] at hnot
                        have h10 : (10 : BitVec 64).toNat = 10 := rfl
                        omega
                      rw [hk10] at hLoopEnc
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_3, mul16_2]
                      refine hMul _ _ _ _ ⟨a2, bw2, _, fb64WordAt_reads (by fperm hml) hwfA2,
                        fb64WordAt_reads (by fperm hml) hwfW2,
                        fb64WordAt_to_slot (by fperm hml), fun b3 m7 hwf3 h3Enc hm7 => ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_4]
                      refine hFromI64 _ _ _ _ ⟨_, fb64WordAt_to_slot (by fperm hm7),
                        fun b4 m8 hwf4 h4Enc hm8 => ?_⟩
                      have h21 : ((21#64 : BitVec 64).toInt : Rat) = 21 := by decide
                      rw [h21] at h4Enc
                      have h21Ne : CReal.ofRat 21 ≠ 0 := by
                        have h : (0 : CReal) < CReal.ofRat 21 :=
                          (CReal.ofRat_lt_iff 0 21).mpr (by decide)
                        exact h.2.symm
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_5, mul16_4]
                      refine hInv _ _ _ _ ⟨b4, _, fb64WordAt_reads hm8 hwf4,
                        fb64WordAt_to_slot (by fperm hm8), fun b5 m9 hwf5 _ h5Enc hm9 => ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      rw [mul16_6, mul16_3, mul16_5]
                      refine hMul _ _ _ _ ⟨b3, b5, _, fb64WordAt_reads (by fperm hm9) hwf3,
                        fb64WordAt_reads hm9 hwf5, fb64WordAt_to_slot (by fperm hm9),
                        fun b6 m10 hwf6 h6Enc hm10 => ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_4, mul16_6]
                      refine hErr _ _ _ _ ⟨b6, _, fb64WordAt_reads hm10 hwf6,
                        fb64WordAt_to_slot (by fperm hm10), fun bErr m11 hwfE hEEnc hm11 => ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1, mul16_4]
                      refine hAdd _ _ _ _ ⟨a1, bErr, _, fb64WordAt_reads (by fperm hm11) hwfA1,
                        fb64WordAt_reads hm11 hwfE, fb64WordAt_to_slot (by fperm hm11),
                        fun bAt m12 hwfAt hAtEnc hm12 => ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_3]
                      refine hFromI64 _ _ _ _ ⟨_, fb64WordAt_to_slot (by fperm hm12),
                        fun b16 m13 hwf16 h16Enc hm13 => ?_⟩
                      have h16 : ((16#64 : BitVec 64).toInt : Rat) = 16 := by decide
                      rw [h16] at h16Enc
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1, mul16_3]
                      refine hMul _ _ _ _ ⟨bAt, b16, _, fb64WordAt_reads (by fperm hm13) hwfAt,
                        fb64WordAt_reads hm13 hwf16, by fperm hm13,
                        fun wRes m14 hwfR hREnc hm14 => ?_⟩
                      refine hQ wRes [bw2, bAt, a2, b16, bErr, b5, b6] m14 hwfR rfl
                        (fun t ht => ?_) (by rw [fb64_arr7_unfold]; fperm hm14)
                      have htHalf := hInHalf t ht
                      have ht21 : b6.Encloses (cPow t 21 / CReal.ofRat 21) := by
                        rw [CReal.div_eq_mul_inv]
                        have hp := h3Enc _ _ (hLoopEnc t ht).2 (hW2Enc t ht)
                        rw [cPow_odd_mul_sq t 10 (by decide)] at hp
                        exact h6Enc _ _ hp (h5Enc _ h4Enc h21Ne)
                      have hRem := hEEnc _ _ ht21 (slvs2_atan_taylor_real htHalf.1 htHalf.2)
                      have hAH : bAt.Encloses (cAtanHalf t) := by
                        rw [show cAtanHalf t =
                          cAtanSumC t 10 + (cAtanHalf t - cAtanSumC t 10) by grind]
                        exact hAtEnc _ _ (hLoopEnc t ht).1 hRem
                      rw [CReal.mul_comm]
                      exact hREnc _ _ hAH h16Enc

/-- WP for `slvs2_ball_atan_point` (fn 33). -/
theorem slvs2_ball_atan_point_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hHalve4 : Γ.Has "slvs2_ball_atan_halve4" slvs2BallAtanHalve4Spec)
    (hTaylor : Γ.Has "slvs2_ball_atan_taylor" slvs2BallAtanTaylorSpec) :
    ∀ xs m Q X, slvs2BallAtanPointSpec xs m Q X →
      Func.wp Γ slvs2_ball_atan_point.body xs m Q X := by
  dsimp [slvs2_ball_atan_point]
  rintro ⟨resPtr, xPtr, wPtr, ⟨⟩⟩ m Q X ⟨wx, wks, R, hWfX, hLen, hMem, hQ⟩
  rcases wks with _ | ⟨w0, rest⟩ <;> simp at hLen
  have hRX := fb64WordAt_reads (by fperm hMem) hWfX
  have hzAdd : wPtr + (0 : BitVec 64) * 16 = wPtr := by rw [mul16_0, BitVec.add_zero]
  unfold Func.wp slvs2_ball_atan_point_body
  sym => fsteps_nogrp; ftactic =>
  refine ⟨_, hRX.2.1, ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hIndet _ _ _ _ ⟨_, by fperm hMem, fun wRes m1 hwfR hRE hm1 =>
          hQ wRes (w0 :: rest) m1 hwfR (by simp [hLen]) (fun t _ => hRE _) (by fperm hm1)⟩
    · ftactic =>
        have hArr : (Fb64Slot wPtr ⋆ Fb64WordAt xPtr wx ⋆
            Slvs2Fb64ArrayAt (wPtr + 16#64) rest ⋆ (Fb64Slot resPtr ⋆ R)) m := by
          unfold Slvs2Fb64ArrayAt at hMem
          have h := fb64WordAt_to_slot (by fperm hMem : (Fb64WordAt wPtr w0 ⋆ _) m)
          fperm h
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1]
        refine hHalve4 _ _ _ _ ⟨wx, rest, _, hWfX, hLen, hArr,
          fun wh rest1 m1 hwfH hRest1L hHEnc hm1 => ?_⟩
        have hRH := fb64WordAt_reads (by fperm hm1) hwfH
        sym => fsteps_nogrp; ftactic =>
        rw [hzAdd]; refine ⟨_, hRH.2.1, ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hIndet _ _ _ _ ⟨_, by fperm hm1, fun wRes m2 hwfR hRE hm2 => ?_⟩
              refine hQ wRes (wh :: rest1) m2 hwfR (by simp [hRest1L]) (fun t _ => hRE _) ?_
              unfold Slvs2Fb64ArrayAt; fperm hm2
          · ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1]
              refine hTaylor _ _ _ _ ⟨wh, rest1, _, hwfH, hRest1L, by fperm hm1,
                fun wRes rest2 m2 hwfR hRest2L hTEnc hm2 => ?_⟩
              refine hQ wRes (wh :: rest2) m2 hwfR (by simp [hRest2L]) (fun t ht => ?_) ?_
              · rw [slvs2_atan_halve4_id t]; exact hTEnc _ (hHEnc t ht)
              · unfold Slvs2Fb64ArrayAt; fperm hm2

/-- WP for `slvs2_ball_asin_point` (fn 34). -/
theorem slvs2_ball_asin_point_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hInv : Γ.Has "slvs_ball_inv" slvs2BallInvSpec)
    (hSqrt : Γ.Has "slvs_ball_sqrt" slvs2BallSqrtSpec)
    (hAtan : Γ.Has "slvs2_ball_atan_point" slvs2BallAtanPointSpec) :
    ∀ xs m Q X, slvs2BallAsinPointSpec xs m Q X →
      Func.wp Γ slvs2_ball_asin_point.body xs m Q X := by
  dsimp [slvs2_ball_asin_point]
  rintro ⟨resPtr, pPtr, wPtr, ⟨⟩⟩ m Q X ⟨wpt, wks, R, hWfP, hLen, hMem, hQ⟩
  rcases wks with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, rest⟩⟩⟩⟩ <;> simp at hLen
  have hRP0 := fb64WordAt_reads (by fperm hMem) hWfP
  have hArr12 : ∀ (a0 a1 a2 a3 : Fb64Word) (rs : List Fb64Word),
      Slvs2Fb64ArrayAt wPtr (a0 :: a1 :: a2 :: a3 :: rs) =
      (Fb64WordAt wPtr a0 ⋆ Fb64WordAt (wPtr + 16#64) a1 ⋆ Fb64WordAt (wPtr + 32#64) a2 ⋆
       Fb64WordAt (wPtr + 48#64) a3 ⋆ Slvs2Fb64ArrayAt (wPtr + 64#64) rs) := by
    intro a0 a1 a2 a3 rs; funext mx
    change (Fb64WordAt wPtr a0 ⋆ (Fb64WordAt (wPtr + 16#64) a1 ⋆
      (Fb64WordAt (wPtr + 16#64 + 16#64) a2 ⋆
        (Fb64WordAt (wPtr + 16#64 + 16#64 + 16#64) a3 ⋆
          Slvs2Fb64ArrayAt (wPtr + 16#64 + 16#64 + 16#64 + 16#64) rs)))) mx = _
    have h1 : wPtr + 16#64 + 16#64 = wPtr + 32#64 := by rw [BitVec.add_assoc]; rfl
    have h2 : wPtr + 32#64 + 16#64 = wPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
    have h3 : wPtr + 48#64 + 16#64 = wPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
    rw [h1, h2, h3]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  unfold Func.wp slvs2_ball_asin_point_body
  sym => fsteps_nogrp; ftactic =>
  refine ⟨_, hRP0.2.1, ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hIndet _ _ _ _ ⟨_, by fperm hMem, fun wRes m1 hwfR hRE hm1 =>
          hQ wRes (w0 :: w1 :: w2 :: w3 :: rest) m1 hwfR (by simp [hLen])
            (fun _ _ _ _ => hRE _) (by fperm hm1)⟩
    · ftactic =>
        rw [hArr12] at hMem
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hFromF64 _ _ _ _ ⟨_, fb64WordAt_to_slot (by fperm hMem),
          fun b0 m1 hwf0 h0F _ hm1 => ?_⟩
        have hOneEnc : b0.Encloses 1 := by
          have h := h0F f64_one_aa.1; rwa [f64_one_aa.2, CReal.ofRat_one] at h
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1]
        refine hSub _ _ _ _ ⟨b0, wpt, _, fb64WordAt_reads hm1 hwf0,
          fb64WordAt_reads (by fperm hm1) hWfP, fb64WordAt_to_slot (by fperm hm1),
          fun b1 m2 hwf1 h1Enc hm2 => ?_⟩
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_2]
        refine hAdd _ _ _ _ ⟨b0, wpt, _, fb64WordAt_reads (by fperm hm2) hwf0,
          fb64WordAt_reads (by fperm hm2) hWfP, fb64WordAt_to_slot (by fperm hm2),
          fun b2 m3 hwf2 h2Enc hm3 => ?_⟩
        have hInd3 : wp Γ Q X (Expr.call (as := [i64]) (bs := []) "brep_fb64_set_indet"
            (Arg.var resPtr, PUnit.unit) fun _ => Expr.ret (rs := []) PUnit.unit) m3 := by
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hIndet _ _ _ _ ⟨_, by fperm hm3, fun wRes m4 hwfR hRE hm4 => ?_⟩
          refine hQ wRes (b0 :: b1 :: b2 :: w3 :: rest) m4 hwfR (by simp [hLen])
            (fun _ _ _ _ => hRE _) ?_
          rw [hArr12]; fperm hm4
        dsimp only
        refine wp_join0_unit_aa (fun _ => hInd3) (fun J0 hJ0 => ?_)
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1]
        refine hSgn _ _ _ _ ⟨b1, _, fb64WordAt_reads (by fperm hm3) hwf1, hm3,
          fun s1 _ _ _ => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact hJ0
          · ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_2]
              refine hSgn _ _ _ _ ⟨b2, _, fb64WordAt_reads hm3 hwf2, hm3, fun s2 _ _ _ => ?_⟩
              sym =>
                fsteps_nogrp
                · ftactic => exact hJ0
                · ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    rw [mul16_3, mul16_1, mul16_2]
                    refine hMul _ _ _ _ ⟨b1, b2, _, fb64WordAt_reads (by fperm hm3) hwf1,
                      fb64WordAt_reads hm3 hwf2, fb64WordAt_to_slot (by fperm hm3),
                      fun b3 m4 hwf3 h3Enc hm4 => ?_⟩
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_3]
                    refine hSgn _ _ _ _ ⟨b3, _, fb64WordAt_reads hm4 hwf3, hm4,
                      fun s3 _ _ _ => ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine hIndet _ _ _ _ ⟨_, by fperm hm4, fun wRes m5 hwfR hRE hm5 => ?_⟩
                          refine hQ wRes (b0 :: b1 :: b2 :: b3 :: rest) m5 hwfR (by simp [hLen])
                            (fun _ _ _ _ => hRE _) (by rw [hArr12]; fperm hm5)
                      · ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1, mul16_3]
                          refine hSqrt _ _ _ _ ⟨b3, _, fb64WordAt_reads hm4 hwf3,
                            fb64WordAt_to_slot (by fperm hm4),
                            fun bSq m5 hwfSq _ hSqEnc hm5 => ?_⟩
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1]
                          refine hSgn _ _ _ _ ⟨bSq, _, fb64WordAt_reads hm5 hwfSq, hm5,
                            fun s4 _ _ _ => ?_⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                refine hIndet _ _ _ _ ⟨_, by fperm hm5,
                                  fun wRes m6 hwfR hRE hm6 => ?_⟩
                                refine hQ wRes (b0 :: bSq :: b2 :: b3 :: rest) m6 hwfR
                                  (by simp [hLen]) (fun _ _ _ _ => hRE _)
                                  (by rw [hArr12]; fperm hm6)
                            · ftactic =>
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                rw [mul16_2, mul16_1]
                                refine hInv _ _ _ _ ⟨bSq, _, fb64WordAt_reads hm5 hwfSq,
                                  fb64WordAt_to_slot (by fperm hm5),
                                  fun bInv m6 hwfI _ hInvEnc hm6 => ?_⟩
                                sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                rw [mul16_3, mul16_2]
                                refine hMul _ _ _ _ ⟨wpt, bInv, _,
                                  fb64WordAt_reads (by fperm hm6) hWfP,
                                  fb64WordAt_reads hm6 hwfI, fb64WordAt_to_slot (by fperm hm6),
                                  fun bArg m7 hwfArg hArgEnc hm7 => ?_⟩
                                sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                rw [mul16_3, mul16_4]
                                refine hAtan _ _ _ _ ⟨bArg, rest, _, hwfArg, hLen, by fperm hm7,
                                  fun wRes rest' m8 hwfR hRL' hAtEnc hm8 => ?_⟩
                                refine hQ wRes (b0 :: bSq :: bInv :: bArg :: rest') m8 hwfR
                                  (by simp [hRL']) (fun t ht hlo hhi => ?_)
                                  (by rw [hArr12]; fperm hm8)
                                obtain ⟨h1mt2, hsPos⟩ := cAsin_denom_pos hlo hhi
                                have hProd : b3.Encloses (1 - t * t) := by
                                  rw [show 1 - t * t = (1 - t) * (1 + t) by grind]
                                  exact h3Enc _ _ (h1Enc 1 t hOneEnc ht) (h2Enc 1 t hOneEnc ht)
                                have hSqt := hSqEnc _ hProd h1mt2.1
                                have hInvT := hInvEnc _ hSqt hsPos.2.symm
                                have hArgT : bArg.Encloses (t / cSqrt (1 - t * t)) := by
                                  rw [CReal.div_eq_mul_inv]; exact hArgEnc t _ ht hInvT
                                exact hAtEnc _ hArgT

/-- WP for `slvs2_ball_hull` (fn 35). -/
theorem slvs2_ball_hull_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hErr : Γ.Has "slvs2_ball_err_from_abs" slvs2BallErrFromAbsSpec) :
    ∀ xs m Q X, slvs2BallHullSpec xs m Q X →
      Func.wp Γ slvs2_ball_hull.body xs m Q X := by
  dsimp [slvs2_ball_hull]
  rintro ⟨resPtr, loPtr, hiPtr, wPtr, ⟨⟩⟩ m Q X ⟨wLo, wHi, wks, R, hWfLo, hWfHi, hLen, hMem, hQ⟩
  rcases wks with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at hLen
  have hRLo := fb64WordAt_reads (by fperm hMem) hWfLo
  have hRHi := fb64WordAt_reads (by fperm hMem) hWfHi
  have hInd0 : wp Γ Q X (Expr.call (as := [i64]) (bs := []) "brep_fb64_set_indet"
      (Arg.var resPtr, PUnit.unit) fun _ => Expr.ret PUnit.unit) m := by
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hIndet _ _ _ _ ⟨_, by fperm hMem, fun wRes m1 hwfR hRE hm1 =>
      hQ wRes [w0, w1, w2, w3] m1 hwfR rfl (fun _ _ _ _ _ _ _ => hRE _) (by fperm hm1)⟩
  unfold Func.wp slvs2_ball_hull_body
  refine wp_join0_unit_aa (fun _ => hInd0) (fun J0 hJ0 => ?_)
  sym => fsteps_nogrp; ftactic =>
  refine ⟨_, hRLo.2.1, ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact hJ0
    · ftactic =>
        refine ⟨_, hRHi.2.1, ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact hJ0
          · ftactic =>
              rw [fb64_arr4_unfold] at hMem
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hFromF64 _ _ _ _ ⟨_, fb64WordAt_to_slot (by fperm hMem),
                fun b0 m1 hwf0 h0F _ hm1 => ?_⟩
              have hHalf : b0.Encloses (CReal.ofRat (1 / 2)) := by
                have h := h0F f64_half_aa.1; rwa [f64_half_aa.2] at h
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1]
              refine hAdd _ _ _ _ ⟨wLo, wHi, _, fb64WordAt_reads (by fperm hm1) hWfLo,
                fb64WordAt_reads (by fperm hm1) hWfHi, fb64WordAt_to_slot (by fperm hm1),
                fun b1 m2 hwf1 h1Enc hm2 => ?_⟩
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_2, mul16_1]
              refine hMul _ _ _ _ ⟨b1, b0, _, fb64WordAt_reads hm2 hwf1,
                fb64WordAt_reads (by fperm hm2) hwf0, fb64WordAt_to_slot (by fperm hm2),
                fun b2 m3 hwf2 h2Enc hm3 => ?_⟩
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1]
              refine hSub _ _ _ _ ⟨wHi, wLo, _, fb64WordAt_reads (by fperm hm3) hWfHi,
                fb64WordAt_reads (by fperm hm3) hWfLo, fb64WordAt_to_slot (by fperm hm3),
                fun b1' m4 hwf1' h1'Enc hm4 => ?_⟩
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_3, mul16_1]
              refine hMul _ _ _ _ ⟨b1', b0, _, fb64WordAt_reads hm4 hwf1',
                fb64WordAt_reads (by fperm hm4) hwf0, fb64WordAt_to_slot (by fperm hm4),
                fun b3 m5 hwf3 h3Enc hm5 => ?_⟩
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1, mul16_3]
              refine hErr _ _ _ _ ⟨b3, _, fb64WordAt_reads hm5 hwf3,
                fb64WordAt_to_slot (by fperm hm5), fun bErr m6 hwfE hEEnc hm6 => ?_⟩
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_2, mul16_1]
              refine hAdd _ _ _ _ ⟨b2, bErr, _, fb64WordAt_reads (by fperm hm6) hwf2,
                fb64WordAt_reads hm6 hwfE, by fperm hm6, fun wRes m7 hwfR hREnc hm7 => ?_⟩
              refine hQ wRes [b0, bErr, b2, b3] m7 hwfR rfl
                (fun x y z hx hy hxz hzy =>
                  slvs2_ball_hull_sound
                    (fun x' y' hx' hy' => h2Enc _ _ (h1Enc x' y' hx' hy') hHalf)
                    (fun x' y' hx' hy' => h3Enc _ _ (h1'Enc y' x' hy' hx') hHalf)
                    hEEnc hREnc hx hy hxz hzy)
                (by rw [fb64_arr4_unfold]; fperm hm7)

/-- WP for `slvs2_ball_asin` (fn 36): monotone endpoint-hull `asin` with strict `|a| < 1` guard. -/
theorem slvs2_ball_asin_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hPackS : Γ.Has "slvs2_ball_pack_signed" slvs2BallPackSignedSpec)
    (hAbsLt1 : Γ.Has "slvs2_ball_abs_lt_one" slvs2BallAbsLtOneSpec)
    (hAsinPt : Γ.Has "slvs2_ball_asin_point" slvs2BallAsinPointSpec)
    (hHull : Γ.Has "slvs2_ball_hull" slvs2BallHullSpec) :
    ∀ xs m Q X, slvs2BallAsinSpec xs m Q X →
      Func.wp Γ slvs2_ball_asin.body xs m Q X := by
  dsimp [slvs2_ball_asin]
  rintro ⟨resPtr, aPtr, wPtr, ⟨⟩⟩ m Q X ⟨wa, wks, R, hWfA, hLen, hMem, hQ⟩
  rcases wks with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, rest⟩⟩⟩⟩ <;> simp at hLen
  have hArr16 : ∀ (a0 a1 a2 a3 : Fb64Word) (rs : List Fb64Word),
      Slvs2Fb64ArrayAt wPtr (a0 :: a1 :: a2 :: a3 :: rs) =
      (Fb64WordAt wPtr a0 ⋆ Fb64WordAt (wPtr + 16#64) a1 ⋆ Fb64WordAt (wPtr + 32#64) a2 ⋆
       Fb64WordAt (wPtr + 48#64) a3 ⋆ Slvs2Fb64ArrayAt (wPtr + 64#64) rs) := by
    intro a0 a1 a2 a3 rs; funext mx
    change (Fb64WordAt wPtr a0 ⋆ (Fb64WordAt (wPtr + 16#64) a1 ⋆
      (Fb64WordAt (wPtr + 16#64 + 16#64) a2 ⋆
        (Fb64WordAt (wPtr + 16#64 + 16#64 + 16#64) a3 ⋆
          Slvs2Fb64ArrayAt (wPtr + 16#64 + 16#64 + 16#64 + 16#64) rs)))) mx = _
    have h1 : wPtr + 16#64 + 16#64 = wPtr + 32#64 := by rw [BitVec.add_assoc]; rfl
    have h2 : wPtr + 32#64 + 16#64 = wPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
    have h3 : wPtr + 48#64 + 16#64 = wPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
    rw [h1, h2, h3]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  have hArr2 : ∀ (a0 a1 : Fb64Word),
      Slvs2Fb64ArrayAt wPtr [a0, a1] = (Fb64WordAt wPtr a0 ⋆ Fb64WordAt (wPtr + 16#64) a1) := by
    intro a0 a1; funext mx; simp only [Slvs2Fb64ArrayAt]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hArr16] at hMem
  unfold Func.wp slvs2_ball_asin_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hAbsLt1 _ _ _ _ ⟨wa, [w0, w1], _, hWfA, rfl, by rw [hArr2]; fperm hMem,
    fun ok wks2 m1 hOk01 hWks2L hm1 hOk1 => ?_⟩
  rcases wks2 with _ | ⟨w0', _ | ⟨w1', _ | ⟨_, _⟩⟩⟩ <;> simp at hWks2L
  rw [hArr2] at hm1
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hIndet _ _ _ _ ⟨_, by fperm hm1, fun wRes m2 hwfR hRE hm2 => ?_⟩
        refine hQ wRes (w0' :: w1' :: w2 :: w3 :: rest) m2 hwfR (by simp [hLen])
          (fun _ _ _ _ => hRE _) (by rw [hArr16]; fperm hm2)
    · ftactic =>
        have hOkEq : ok = 1#64 := by rcases hOk01 with h0 | h1; exact absurd h0 hc; exact h1
        obtain ⟨haFin, _, _, haOpen⟩ := hOk1 hOkEq
        obtain ⟨haExpBd, haExpSe⟩ := fb64_exp_bd_aa hWfA haFin
        have hRA1 := fb64WordAt_reads (by fperm hm1) hWfA
        refine ⟨_, hRA1.2.1, ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h12 : 0 + 12 ≤ (w0' :: w1' :: w2 :: w3 :: rest).length := by simp [hLen]
              have hMemAll : (Slvs2Fb64ArrayAt wPtr (w0' :: w1' :: w2 :: w3 :: rest) ⋆
                  (Fb64Slot resPtr ⋆ Fb64WordAt aPtr wa ⋆ R)) m1 := by
                rw [hArr16]; fperm hm1
              obtain ⟨_, hM12L, _, hSl⟩ := slvs2Fb64ArrayAt_slice (k := 0) (len := 12) h12 hMemAll
              simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, List.drop_zero,
                Slvs2Fb64ArrayAt] at hSl
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hAsinPt _ _ _ _ ⟨wa, (w0' :: w1' :: w2 :: w3 :: rest).take 12, _,
                hWfA, hM12L, by fperm hSl, fun wRes w12' m2 hwfR h12'L hPtEnc hm2 => ?_⟩
              let suf4 := (w0' :: w1' :: w2 :: w3 :: rest).drop 12
              have hFinMem : (Fb64WordAt resPtr wRes ⋆ Fb64WordAt aPtr wa ⋆
                  Slvs2Fb64ArrayAt wPtr (w12' ++ suf4) ⋆ R) m2 := by
                rw [slvs2Fb64ArrayAt_append, h12'L]; fperm hm2
              exact hQ wRes (w12' ++ suf4) m2 hwfR (by simp [h12'L, suf4, hLen]) hPtEnc hFinMem
          · ftactic =>
              refine ⟨_, hRA1.1, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨_, hRA1.2.2.1, ?_⟩; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hPackS _ _ _ _ ⟨_, haExpBd, fb64WordAt_to_slot (by fperm hm1),
                fun wm m2 hwfM hMEnc hm2 => ?_⟩
              have hMidPoint : wm.Encloses
                  (CReal.ofRat (dyadicVal wa.mid_m.toInt wa.exp.toInt)) := by
                have h := hMEnc (CReal.ofRat (dyadicVal wa.mid_m.toInt wa.exp.toInt))
                have hzN : (0 : BitVec 64).toNat = 0 := rfl
                have h0z : Int.ofNat 0 = 0 := rfl
                rw [haExpSe, hzN, h0z, Int.sub_zero, Int.add_zero] at h
                exact h (CReal.le_refl _) (CReal.le_refl _)
              have hRA2 := fb64WordAt_reads (by fperm hm2) hWfA
              sym => fsteps_nogrp; ftactic =>
              refine ⟨_, hRA2.2.1, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨_, hRA2.2.2.1, ?_⟩; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1]
              refine hPack _ _ _ _ ⟨_, haExpBd, fb64WordAt_to_slot (by fperm hm2),
                fun wr m3 hwfRad hRadEnc hm3 => ?_⟩
              have hRadPoint : wr.Encloses
                  (CReal.ofRat (dyadicVal (Int.ofNat wa.rad_m.toNat) wa.exp.toInt)) := by
                have h := hRadEnc (CReal.ofRat (dyadicVal (Int.ofNat wa.rad_m.toNat) wa.exp.toInt))
                have hneF : ¬ ((0 : BitVec 64) ≠ 0#64) := fun hf => hf rfl
                have hzN : (0 : BitVec 64).toNat = 0 := rfl
                have h0z : Int.ofNat 0 = 0 := rfl
                rw [ite_eq_right hneF, hzN, h0z, Int.sub_zero, Int.add_zero,
                  bv32_sw64_aa, haExpSe] at h
                exact h (CReal.le_refl _) (CReal.le_refl _)
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_2, mul16_1]
              refine hSub _ _ _ _ ⟨wm, wr, _, fb64WordAt_reads (by fperm hm3) hwfM,
                fb64WordAt_reads hm3 hwfRad, fb64WordAt_to_slot (by fperm hm3),
                fun wLo m4 hwfLo hLoEnc hm4 => ?_⟩
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_3, mul16_1]
              refine hAdd _ _ _ _ ⟨wm, wr, _, fb64WordAt_reads (by fperm hm4) hwfM,
                fb64WordAt_reads (by fperm hm4) hwfRad, fb64WordAt_to_slot (by fperm hm4),
                fun wHi m5 hwfHi hHiEnc hm5 => ?_⟩
              have hLoPt : wLo.Encloses (CReal.ofRat (fb64ToKrawIv wa).lo) := by
                unfold fb64ToKrawIv
                have hsub : dyadicVal (wa.mid_m.toInt - Int.ofNat wa.rad_m.toNat) wa.exp.toInt =
                    dyadicVal wa.mid_m.toInt wa.exp.toInt -
                      dyadicVal (Int.ofNat wa.rad_m.toNat) wa.exp.toInt := by
                  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_sub]
                  grind
                rw [hsub, CReal.ofRat_sub]; exact hLoEnc _ _ hMidPoint hRadPoint
              have hHiPt : wHi.Encloses (CReal.ofRat (fb64ToKrawIv wa).hi) := by
                unfold fb64ToKrawIv
                have hadd : dyadicVal (wa.mid_m.toInt + Int.ofNat wa.rad_m.toNat) wa.exp.toInt =
                    dyadicVal wa.mid_m.toInt wa.exp.toInt +
                      dyadicVal (Int.ofNat wa.rad_m.toNat) wa.exp.toInt := by
                  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_add]
                  grind
                rw [hadd, CReal.ofRat_add]; exact hHiEnc _ _ hMidPoint hRadPoint
              have hep := fb64_encloses_endpoints wa
              have hloOp := haOpen _ hep.1
              have hhiOp := haOpen _ hep.2
              have hAsLoMem : (Fb64Slot wPtr ⋆ Fb64WordAt (wPtr + 32#64) wLo ⋆
                  Slvs2Fb64ArrayAt (wPtr + 64#64) rest ⋆
                  (Fb64Slot resPtr ⋆ Fb64WordAt aPtr wa ⋆ Fb64WordAt (wPtr + 16#64) wr ⋆
                   Fb64WordAt (wPtr + 48#64) wHi ⋆ R)) m5 := by
                have h := fb64WordAt_to_slot (by fperm hm5 : (Fb64WordAt wPtr wm ⋆ _) m5)
                fperm h
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_2, mul16_4]
              refine hAsinPt _ _ _ _ ⟨wLo, rest, _, hwfLo, hLen, hAsLoMem,
                fun wAsLo rest1 m6 hwfAL hRL1 hALEnc hm6 => ?_⟩
              have hAsHiMem : (Fb64Slot (wPtr + 16#64) ⋆ Fb64WordAt (wPtr + 48#64) wHi ⋆
                  Slvs2Fb64ArrayAt (wPtr + 64#64) rest1 ⋆
                  (Fb64Slot resPtr ⋆ Fb64WordAt aPtr wa ⋆ Fb64WordAt wPtr wAsLo ⋆
                   Fb64WordAt (wPtr + 32#64) wLo ⋆ R)) m6 := by
                have h := fb64WordAt_to_slot (by fperm hm6 : (Fb64WordAt (wPtr + 16#64) wr ⋆ _) m6)
                fperm h
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1, mul16_3, mul16_4]
              refine hAsinPt _ _ _ _ ⟨wHi, rest1, _, hwfHi, hRL1, hAsHiMem,
                fun wAsHi rest2 m7 hwfAH hRL2 hAHEnc hm7 => ?_⟩
              have h4 : 0 + 4 ≤ rest2.length := by omega
              obtain ⟨_, hR4L, _, hSl4⟩ := slvs2Fb64ArrayAt_slice (k := 0) (len := 4) h4
                (by fperm hm7 : (Slvs2Fb64ArrayAt (wPtr + 64#64) rest2 ⋆ _) m7)
              simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, List.drop_zero,
                Slvs2Fb64ArrayAt] at hSl4
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1, mul16_4]
              refine hHull _ _ _ _ ⟨wAsLo, wAsHi, rest2.take 4, _, hwfAL, hwfAH, hR4L,
                by fperm hSl4, fun wRes r4' m8 hwfR hR4'L hHullEnc hm8 => ?_⟩
              let rest3 := r4' ++ rest2.drop 4
              have hR3L : rest3.length = 12 := by simp [rest3, hR4'L, hRL2]
              refine hQ wRes (wAsLo :: wAsHi :: wLo :: wHi :: rest3) m8 hwfR (by simp [hR3L])
                (fun x hx _ _ => slvs2_asin_endpoint_hull_encloses haFin haOpen
                  (hALEnc _ hLoPt hloOp.1 hloOp.2) (hAHEnc _ hHiPt hhiOp.1 hhiOp.2)
                  hHullEnc x hx) ?_
              rw [hArr16]
              have hRe : (Slvs2Fb64ArrayAt (wPtr + 64#64) rest3 ⋆
                  (Fb64WordAt resPtr wRes ⋆ Fb64WordAt aPtr wa ⋆ Fb64WordAt wPtr wAsLo ⋆
                   Fb64WordAt (wPtr + 16#64) wAsHi ⋆ Fb64WordAt (wPtr + 32#64) wLo ⋆
                   Fb64WordAt (wPtr + 48#64) wHi ⋆ R)) m8 := by
                dsimp only [rest3]; rw [slvs2Fb64ArrayAt_append, hR4'L]; fperm hm8
              fperm hRe

/-- WP for `slvs2_ball_acos` (fn 37): `[pi/2] - asin([a])` using 59-bit Machin `pi/2`. -/
theorem slvs2_ball_acos_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hPackS : Γ.Has "slvs2_ball_pack_signed" slvs2BallPackSignedSpec)
    (hAsin : Γ.Has "slvs2_ball_asin" slvs2BallAsinSpec) :
    ∀ xs m Q X, slvs2BallAcosSpec xs m Q X →
      Func.wp Γ slvs2_ball_acos.body xs m Q X := by
  dsimp [slvs2_ball_acos]
  rintro ⟨resPtr, aPtr, wPtr, ⟨⟩⟩ m Q X ⟨wa, wks, R, hWfA, hLen, hMem, hQ⟩
  rcases wks with _ | ⟨w0, _ | ⟨w1, rest⟩⟩ <;> simp at hLen
  have hArr18 : ∀ (a0 a1 : Fb64Word) (rs : List Fb64Word),
      Slvs2Fb64ArrayAt wPtr (a0 :: a1 :: rs) =
      (Fb64WordAt wPtr a0 ⋆ Fb64WordAt (wPtr + 16#64) a1 ⋆ Slvs2Fb64ArrayAt (wPtr + 32#64) rs) := by
    intro a0 a1 rs; funext mx
    change (Fb64WordAt wPtr a0 ⋆ (Fb64WordAt (wPtr + 16#64) a1 ⋆
      Slvs2Fb64ArrayAt (wPtr + 16#64 + 16#64) rs)) mx = _
    have h1 : wPtr + 16#64 + 16#64 = wPtr + 32#64 := by rw [BitVec.add_assoc]; rfl
    rw [h1]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hArr18] at hMem
  have hAsinPre : (Fb64Slot (wPtr + 16#64) ⋆ Fb64WordAt aPtr wa ⋆
      Slvs2Fb64ArrayAt (wPtr + 32#64) rest ⋆ (Fb64Slot resPtr ⋆ Fb64WordAt wPtr w0 ⋆ R)) m := by
    have h := fb64WordAt_to_slot (by fperm hMem : (Fb64WordAt (wPtr + 16#64) w1 ⋆ _) m)
    fperm h
  unfold Func.wp slvs2_ball_acos_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1, mul16_2]
  refine hAsin _ _ _ _ ⟨wa, rest, _, hWfA, hLen, hAsinPre,
    fun wAs rest1 m1 hwfAs hRL1 hAsEnc hm1 => ?_⟩
  have hRAs := fb64WordAt_reads (by fperm hm1) hwfAs
  sym => fsteps_nogrp; ftactic =>
  rw [mul16_1]; refine ⟨_, hRAs.2.1, ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hIndet _ _ _ _ ⟨_, by fperm hm1, fun wRes m2 hwfR hRE hm2 => ?_⟩
        refine hQ wRes (w0 :: wAs :: rest1) m2 hwfR (by simp [hRL1])
          (fun _ _ _ _ => hRE _) (by rw [hArr18]; fperm hm2)
    · ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hPackS _ _ _ _ ⟨_, by decide, fb64WordAt_to_slot (by fperm hm1),
          fun wPi2 m2 hwfP hPEnc hm2 => ?_⟩
        have hPi2Enc : wPi2.Encloses (CReal.ofRat (1 / 2) * cPi) := by
          have hb := machin_pih_59_bounds
          have h := hPEnc (CReal.ofRat (1 / 2) * cPi)
          have hmE : (905502432259640355 : BitVec 64).toInt = 905502432259640355 := by decide
          have heE : (BitVec.signExtend 64 (-59 : BitVec 32)).toInt = -59 := by decide
          have hr1 : (1#64 : BitVec 64).toNat = 1 := rfl
          rw [hmE, heE, hr1] at h
          exact h hb.1 hb.2
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [mul16_1]
        refine hSub _ _ _ _ ⟨wPi2, wAs, _, fb64WordAt_reads hm2 hwfP,
          fb64WordAt_reads (by fperm hm2) hwfAs, by fperm hm2,
          fun wRes m3 hwfR hREnc hm3 => ?_⟩
        refine hQ wRes (wPi2 :: wAs :: rest1) m3 hwfR (by simp [hRL1])
          (fun x hx hlo hhi => hREnc _ _ hPi2Enc (hAsEnc x hx hlo hhi))
          (by rw [hArr18]; fperm hm3)

end

#assert_std3 slvs2_ball_atan_halve4_wp
#assert_std3 slvs2_ball_atan_taylor_wp
#assert_std3 slvs2_ball_atan_point_wp
#assert_std3 slvs2_ball_asin_point_wp
#assert_std3 slvs2_ball_hull_wp
#assert_std3 slvs2_ball_asin_wp
#assert_std3 slvs2_ball_acos_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2AtanAsinWp
