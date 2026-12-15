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
import LeanQbe.T.Examples.Flint.Proofs.RealTransBase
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
# `NumOpt.Slvs.Proofs.Slvs2CheckSinCosWp`: FrameCalc V2.10 WPs for Pure-GPR `sin` & `cos`

Verifies functions `26`–`30` of `slvs2_krawczyk_checker.h` (`<= std3`, `0 sorry`, FrameCalc V2.10):
1. `slvs2_ball_sin_cos_reduce` (3-part 114-bit Machin `pi/2` range reduction)
2. `slvs2_ball_sin_taylor` (10-term alternating Leibniz Taylor series)
3. `slvs2_ball_cos_taylor` (10-term alternating Leibniz Taylor series)
4. `slvs2_ball_sin_cos_core` (non-null simultaneous `sin`/`cos` + 1-Lipschitz + quadrant rotation)
5. `slvs2_ball_sin_cos` (nullable wrapper around `slvs2_ball_sin_cos_core`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2SinCosWp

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

/-! ## 1. Auxiliary Taylor Recurrence, Constant, & Memory Helpers -/

private theorem f64_one_enc :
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

private theorem sin_term_step (u : Rat) (j : Nat) (hj : 1 ≤ j) :
    CReal.ofRat (u ^ (2 * j - 1) / (natFact (2 * j - 1) : Rat)) * CReal.ofRat (u * u) *
      (CReal.ofRat (((2 * j) * (2 * j + 1) : Nat) : Rat))⁻¹ =
    CReal.ofRat (u ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat)) := by
  rw [← CReal.ofRat_mul, ← CReal.ofRat_inv, ← CReal.ofRat_mul]
  congr 1
  have hpow : u ^ (2 * j - 1) * (u * u) = u ^ (2 * j + 1) := by
    rw [show 2 * j + 1 = (2 * j - 1) + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ]; grind
  have hfact : natFact (2 * j + 1) = natFact (2 * j - 1) * ((2 * j) * (2 * j + 1)) := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1) = 2 * k + 2 by omega]
    change ((2 * k + 1) + 2) * (((2 * k + 1) + 1) * natFact (2 * k + 1)) = _
    grind
  have hfactR : (natFact (2 * j + 1) : Rat) =
      (natFact (2 * j - 1) : Rat) * (((2 * j) * (2 * j + 1) : Nat) : Rat) := by
    rw [hfact, Rat.natCast_mul]
  rw [Rat.div_def, Rat.div_def, hfactR, Rat.inv_mul_rev, ← hpow]; grind

private theorem cos_term_step (u : Rat) (j : Nat) (hj : 1 ≤ j) :
    CReal.ofRat (u ^ (2 * (j - 1)) / (natFact (2 * (j - 1)) : Rat)) * CReal.ofRat (u * u) *
      (CReal.ofRat (((2 * j - 1) * (2 * j) : Nat) : Rat))⁻¹ =
    CReal.ofRat (u ^ (2 * j) / (natFact (2 * j) : Rat)) := by
  rw [← CReal.ofRat_mul, ← CReal.ofRat_inv, ← CReal.ofRat_mul]
  congr 1
  have hpow : u ^ (2 * (j - 1)) * (u * u) = u ^ (2 * j) := by
    rw [show 2 * j = 2 * (j - 1) + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ]; grind
  have hfact : natFact (2 * j) = natFact (2 * (j - 1)) * ((2 * j - 1) * (2 * j)) := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1 - 1) = 2 * k by omega,
      show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    change (2 * k + 2) * ((2 * k + 1) * natFact (2 * k)) = _
    grind
  have hfactR : (natFact (2 * j) : Rat) =
      (natFact (2 * (j - 1)) : Rat) * (((2 * j - 1) * (2 * j) : Nat) : Rat) := by
    rw [hfact, Rat.natCast_mul]
  rw [Rat.div_def, Rat.div_def, hfactR, Rat.inv_mul_rev, ← hpow]; grind

private theorem rtSinSum_one (u : Rat) : rtSinSum u 1 = u := by
  change (0 : Rat) + (if 0 % 2 = 1 then (-1 : Rat) else 1) * u ^ 1 / (natFact 1 : Rat) = u
  have hf : (natFact 1 : Rat) = 1 := rfl
  rw [hf, Rat.pow_one]; simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte]; grind

private theorem rtCosSum_one (u : Rat) : rtCosSum u 1 = 1 := by
  change (0 : Rat) + (if 0 % 2 = 1 then (-1 : Rat) else 1) * u ^ 0 / (natFact 0 : Rat) = 1
  have hf : (natFact 0 : Rat) = 1 := rfl
  rw [hf, Rat.pow_zero]; simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte]; grind

private theorem rtSinSum_succ_odd (u : Rat) (j : Nat) (hodd : j % 2 = 1) :
    CReal.ofRat (rtSinSum u j) - CReal.ofRat (u ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat)) =
    CReal.ofRat (rtSinSum u (j + 1)) := by
  rw [← CReal.ofRat_sub]; congr 1
  change rtSinSum u j - u ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat) =
    rtSinSum u j + (if j % 2 = 1 then (-1 : Rat) else 1) * u ^ (2 * j + 1) /
      (natFact (2 * j + 1) : Rat)
  simp only [hodd, ↓reduceIte]; grind

private theorem rtSinSum_succ_even (u : Rat) (j : Nat) (hev : j % 2 = 0) :
    CReal.ofRat (rtSinSum u j) + CReal.ofRat (u ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat)) =
    CReal.ofRat (rtSinSum u (j + 1)) := by
  rw [← CReal.ofRat_add]; congr 1
  change rtSinSum u j + u ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat) =
    rtSinSum u j + (if j % 2 = 1 then (-1 : Rat) else 1) * u ^ (2 * j + 1) /
      (natFact (2 * j + 1) : Rat)
  have hne : ¬ j % 2 = 1 := by omega
  simp only [hne, ↓reduceIte]; grind

private theorem rtCosSum_succ_odd (u : Rat) (j : Nat) (hodd : j % 2 = 1) :
    CReal.ofRat (rtCosSum u j) - CReal.ofRat (u ^ (2 * j) / (natFact (2 * j) : Rat)) =
    CReal.ofRat (rtCosSum u (j + 1)) := by
  rw [← CReal.ofRat_sub]; congr 1
  change rtCosSum u j - u ^ (2 * j) / (natFact (2 * j) : Rat) =
    rtCosSum u j + (if j % 2 = 1 then (-1 : Rat) else 1) * u ^ (2 * j) / (natFact (2 * j) : Rat)
  simp only [hodd, ↓reduceIte]; grind

private theorem rtCosSum_succ_even (u : Rat) (j : Nat) (hev : j % 2 = 0) :
    CReal.ofRat (rtCosSum u j) + CReal.ofRat (u ^ (2 * j) / (natFact (2 * j) : Rat)) =
    CReal.ofRat (rtCosSum u (j + 1)) := by
  rw [← CReal.ofRat_add]; congr 1
  change rtCosSum u j + u ^ (2 * j) / (natFact (2 * j) : Rat) =
    rtCosSum u j + (if j % 2 = 1 then (-1 : Rat) else 1) * u ^ (2 * j) / (natFact (2 * j) : Rat)
  have hne : ¬ j % 2 = 1 := by omega
  simp only [hne, ↓reduceIte]; grind

private theorem bv64_and1_odd {j : BitVec 64} (hne : j &&& 1#64 ≠ 0#64) : j.toNat % 2 = 1 := by
  have h : (j &&& 1#64).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod] at h
  omega

private theorem bv64_and1_even {j : BitVec 64} (heq : j &&& 1#64 = 0#64) : j.toNat % 2 = 0 := by
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod] at h
  exact h

private theorem fb64_exp_le_2p40 {w : Fb64Word} (hwf : w.Wf) (hfin : w.rad_m ≠ fb64IndetRad) :
    Int.ofNat (w.exp.signExtend 64).toInt.natAbs ≤ 2 ^ 40 ∧
    (w.exp.signExtend 64).toInt = w.exp.toInt := by
  have hF := hwf.resolve_left hfin
  have hse : (w.exp.signExtend 64).toInt = w.exp.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have he : w.exp.toInt.natAbs ≤ 2 ^ 29 := by
    have h := hF.2.2; unfold fb64MaxExp at h
    have h1 : (1 <<< 29 : Int) = 2 ^ 29 := by decide
    rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
  exact ⟨by rw [hse]; simp only [Int.ofNat_eq_natCast]; omega, hse⟩

private theorem bv32_setWidth64_toNat_sc (r : BitVec 32) : (r.setWidth 64).toNat = r.toNat := by
  have hr := r.isLt
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem fb64_arr3_unfold (p : BitVec 64) (w0 w1 w2 : Fb64Word) :
    Slvs2Fb64ArrayAt p [w0, w1, w2] =
      (Fb64WordAt p w0 ⋆ Fb64WordAt (p + 16#64) w1 ⋆ Fb64WordAt (p + 32#64) w2) := by
  funext m
  simp only [Slvs2Fb64ArrayAt]
  have h32 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [h32]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem fb64_arr13_unfold (p : BitVec 64)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Fb64Word) :
    Slvs2Fb64ArrayAt p [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] =
      (Fb64WordAt p a0 ⋆ Fb64WordAt (p + 16#64) a1 ⋆ Fb64WordAt (p + 32#64) a2 ⋆
       Fb64WordAt (p + 48#64) a3 ⋆ Fb64WordAt (p + 64#64) a4 ⋆ Fb64WordAt (p + 80#64) a5 ⋆
       Fb64WordAt (p + 96#64) a6 ⋆ Fb64WordAt (p + 112#64) a7 ⋆ Fb64WordAt (p + 128#64) a8 ⋆
       Fb64WordAt (p + 144#64) a9 ⋆ Fb64WordAt (p + 160#64) a10 ⋆ Fb64WordAt (p + 176#64) a11 ⋆
       Fb64WordAt (p + 192#64) a12) := by
  funext m; simp only [Slvs2Fb64ArrayAt, BitVec.add_assoc]
  have h2 : (16#64 : BitVec 64) + 16#64 = 32#64 := rfl
  have h3 : (16#64 : BitVec 64) + 32#64 = 48#64 := rfl
  have h4 : (16#64 : BitVec 64) + 48#64 = 64#64 := rfl
  have h5 : (16#64 : BitVec 64) + 64#64 = 80#64 := rfl
  have h6 : (16#64 : BitVec 64) + 80#64 = 96#64 := rfl
  have h7 : (16#64 : BitVec 64) + 96#64 = 112#64 := rfl
  have h8 : (16#64 : BitVec 64) + 112#64 = 128#64 := rfl
  have h9 : (16#64 : BitVec 64) + 128#64 = 144#64 := rfl
  have h10 : (16#64 : BitVec 64) + 144#64 = 160#64 := rfl
  have h11 : (16#64 : BitVec 64) + 160#64 = 176#64 := rfl
  have h12 : (16#64 : BitVec 64) + 176#64 = 192#64 := rfl
  rw [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem mem_cast_of {Q P : Mem 64 → Prop} {m1 m2 : Mem 64}
    (_hsrc : Q m1) (h : P m1) (heq : m1 = m2 := by rfl) : P m2 := heq ▸ h

private theorem wp_join0_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hbody : ∀ J : Cont [], wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m)
    (hentry : ∀ J : Cont [], wp Γ Q X (Expr.jump J ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join_state0 (α := Unit) (Inv := fun _ m' => m' = m)
    (fun J _ _ hEq => hEq ▸ hbody J)
    (fun J hJ => hentry J (hJ () m rfl))

private theorem wp_join0_ret {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont [] [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont []}
    (hbody : ∀ J : Cont [], ∀ m', Q () m' → wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m')
    (hentry : ∀ J : Cont [], (∀ m', Q () m' → wp Γ Q X (Expr.jump J ()) m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join_state0 (α := Unit) (Inv := fun _ m' => Q () m')
    (fun J _ m' hQ => hbody J m' hQ)
    (fun J hJ => hentry J (fun m' hQ => hJ () m' hQ))

private theorem m16_0 : (0 : BitVec 64) * 16 = 0#64 := rfl

private theorem m16_1 : (1 : BitVec 64) * 16 = 16#64 := rfl
private theorem m16_2 : (2 : BitVec 64) * 16 = 32#64 := rfl
private theorem m16_3 : (3 : BitVec 64) * 16 = 48#64 := rfl
private theorem m16_4 : (4 : BitVec 64) * 16 = 64#64 := rfl
private theorem m16_5 : (5 : BitVec 64) * 16 = 80#64 := rfl
private theorem m16_6 : (6 : BitVec 64) * 16 = 96#64 := rfl
private theorem m16_7 : (7 : BitVec 64) * 16 = 112#64 := rfl
private theorem m16_8 : (8 : BitVec 64) * 16 = 128#64 := rfl
private theorem m16_9 : (9 : BitVec 64) * 16 = 144#64 := rfl
private theorem m16_10 : (10 : BitVec 64) * 16 = 160#64 := rfl
private theorem m16_13 : (13 : BitVec 64) * 16 = 208#64 := rfl
private theorem m16_14 : (14 : BitVec 64) * 16 = 224#64 := rfl

/-! ## 2. WPs for Functions `26`–`30` -/

public section

/-- WP for `slvs2_ball_sin_cos_reduce` (fn 26): 3-part 114-bit Machin `pi/2` range reduction. -/
theorem slvs2_ball_sin_cos_reduce_wp (Γ : Env)
    (hFromI64 : Γ.Has "slvs2_ball_from_i64" slvs2BallFromI64Spec)
    (hPackS : Γ.Has "slvs2_ball_pack_signed" slvs2BallPackSignedSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec) :
    ∀ xs m Q X, slvs2BallSinCosReduceSpec xs m Q X →
      Func.wp Γ slvs2_ball_sin_cos_reduce.body xs m Q X := by
  dsimp [slvs2_ball_sin_cos_reduce]
  rintro ⟨rOutPtr, xmPtr, k, workPtr, ⟨⟩⟩ m Q X ⟨wxm, wks, R, hWfXm, hLen, hMem, hQ⟩
  rcases wks with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hLen
  unfold Func.wp slvs2_ball_sin_cos_reduce_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hk0 : k = 0#64 := hc
        obtain ⟨hld0, hok0, hld1, hok1, hld2, hok2, hm3⟩ := fb64Slot_copy (by fperm hMem :
          (Fb64Slot rOutPtr ⋆ Fb64WordAt xmPtr wxm ⋆ (Slvs2Fb64ArrayAt workPtr [w0, w1, w2] ⋆ R)) m)
        refine ⟨_, hld0, hok0, ?_⟩; sym => fsteps_nogrp; ftactic =>
        refine ⟨_, hld1, hok1, ?_⟩; sym => fsteps_nogrp; ftactic =>
        refine ⟨_, hld2, hok2, ?_⟩
        refine hQ wxm [w0, w1, w2] _ hWfXm rfl (fun x hx => ?_) (mem_cast_of hm3 (by fperm hm3))
        rw [hk0, BitVec.toInt_zero, show (IntCast.intCast 0 : Rat) = 0 from rfl,
          CReal.ofRat_zero, CReal.zero_mul, CReal.sub_zero]
        exact hx
    · ftactic =>
        rw [fb64_arr3_unfold] at hMem
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hFromI64 _ _ _ _ ⟨_, fb64WordAt_to_slot (by fperm hMem),
          fun wk m1 hwfK hKEnc hm1 => ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_1]
            refine hPackS _ _ _ _ ⟨_, by decide, fb64WordAt_to_slot (by fperm hm1),
              fun wh0 m2 hwfH0 hH0Enc hm2 => ?_⟩
            have hH0 : wh0.Encloses (CReal.ofRat (dyadicVal 215888603272 (-37))) := by
              have h := hH0Enc (CReal.ofRat (dyadicVal 215888603272 (-37)))
              have hmE : (215888603272 : BitVec 64).toInt = 215888603272 := by decide
              have heE : (BitVec.signExtend 64 (-37 : BitVec 32)).toInt = -37 := by decide
              have hzN : (0 : BitVec 64).toNat = 0 := rfl
              have h0z : Int.ofNat 0 = 0 := rfl
              rw [hmE, heE, hzN, h0z, Int.sub_zero, Int.add_zero] at h
              exact h (CReal.le_refl _) (CReal.le_refl _)
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2, m16_1]
                refine hMul _ _ _ _ ⟨wk, wh0, _, fb64WordAt_reads (by fperm hm2) hwfK,
                  fb64WordAt_reads hm2 hwfH0, fb64WordAt_to_slot (by fperm hm2),
                  fun wp0 m3 hwfP0 hP0Enc hm3 => ?_⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
                    refine hSub _ _ _ _ ⟨wxm, wp0, _, fb64WordAt_reads (by fperm hm3) hWfXm,
                      fb64WordAt_reads hm3 hwfP0, by fperm hm3, fun wr0 m4 hwfR0 hR0Enc hm4 => ?_⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_1]
                        refine hPackS _ _ _ _ ⟨_, by decide, fb64WordAt_to_slot (by fperm hm4),
                          fun wh1 m5 hwfH1 hH1Enc hm5 => ?_⟩
                        have hH1 : wh1.Encloses (CReal.ofRat (dyadicVal 96840404044 (-75))) := by
                          have h := hH1Enc (CReal.ofRat (dyadicVal 96840404044 (-75)))
                          have hmE : (96840404044 : BitVec 64).toInt = 96840404044 := by decide
                          have heE : (BitVec.signExtend 64 (-75 : BitVec 32)).toInt = -75 :=
                            by decide
                          have hzN : (0 : BitVec 64).toNat = 0 := rfl
                          have h0z : Int.ofNat 0 = 0 := rfl
                          rw [hmE, heE, hzN, h0z, Int.sub_zero, Int.add_zero] at h
                          exact h (CReal.le_refl _) (CReal.le_refl _)
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2, m16_1]
                            refine hMul _ _ _ _ ⟨wk, wh1, _, fb64WordAt_reads (by fperm hm5) hwfK,
                              fb64WordAt_reads hm5 hwfH1, fb64WordAt_to_slot (by fperm hm5),
                              fun wp1 m6 hwfP1 hP1Enc hm6 => ?_⟩
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
                                refine hSub _ _ _ _ ⟨wr0, wp1, _,
                                  fb64WordAt_reads (by fperm hm6) hwfR0, fb64WordAt_reads hm6 hwfP1,
                                  fb64WordAt_to_slot (by fperm hm6),
                                  fun wr1 m7 hwfR1 hR1Enc hm7 => ?_⟩
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_1]
                                    refine hPackS _ _ _ _ ⟨_, by decide,
                                      fb64WordAt_to_slot (by fperm hm7),
                                      fun wh2 m8 hwfH2 hH2Enc hm8 => ?_⟩
                                    have hH2 : wh2.Encloses (CReal.ofRat (1 / 2) * cPi -
                                        CReal.ofRat (dyadicVal 215888603272 (-37)) -
                                        CReal.ofRat (dyadicVal 96840404044 (-75))) := by
                                      have hb := machin_pih_h2_in_ball
                                      have h := hH2Enc (CReal.ofRat (1 / 2) * cPi -
                                        CReal.ofRat (dyadicVal 215888603272 (-37)) -
                                        CReal.ofRat (dyadicVal 96840404044 (-75)))
                                      have hmE : (219384907489 : BitVec 64).toInt =
                                          219384907489 := by decide
                                      have heE : (BitVec.signExtend 64 (-114 : BitVec 32)).toInt =
                                          -114 := by decide
                                      have hr1 : (1#64 : BitVec 64).toNat = 1 := rfl
                                      rw [hmE, heE, hr1] at h
                                      exact h hb.1 hb.2
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                        rw [m16_2, m16_1]
                                        refine hMul _ _ _ _ ⟨wk, wh2, _,
                                          fb64WordAt_reads (by fperm hm8) hwfK,
                                          fb64WordAt_reads hm8 hwfH2,
                                          fb64WordAt_to_slot (by fperm hm8),
                                          fun wp2 m9 hwfP2 hP2Enc hm9 => ?_⟩
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                            rw [m16_2]
                                            refine hSub _ _ _ _ ⟨wr1, wp2, _,
                                              fb64WordAt_reads (by fperm hm9) hwfR1,
                                              fb64WordAt_reads hm9 hwfP2,
                                              fb64WordAt_to_slot (by fperm hm9),
                                              fun wr2 m10 hwfR2 hR2Enc hm10 => ?_⟩
                                            refine hQ wr2 [wk, wh2, wp2] m10 hwfR2 rfl
                                              (fun x hx => ?_)
                                              (by rw [fb64_arr3_unfold]; fperm hm10)
                                            have h0 := hR0Enc x _ hx (hP0Enc _ _ hKEnc hH0)
                                            have h1 := hR1Enc _ _ h0 (hP1Enc _ _ hKEnc hH1)
                                            have h2 := hR2Enc _ _ h1 (hP2Enc _ _ hKEnc hH2)
                                            have hid : x - CReal.ofRat (k.toInt : Rat) *
                                                CReal.ofRat (dyadicVal 215888603272 (-37)) -
                                                CReal.ofRat (k.toInt : Rat) *
                                                  CReal.ofRat (dyadicVal 96840404044 (-75)) -
                                                CReal.ofRat (k.toInt : Rat) *
                                                  (CReal.ofRat (1 / 2) * cPi -
                                                    CReal.ofRat (dyadicVal 215888603272 (-37)) -
                                                    CReal.ofRat (dyadicVal 96840404044 (-75))) =
                                                x - CReal.ofRat (k.toInt : Rat) *
                                                  (CReal.ofRat (1 / 2) * cPi) := by grind
                                            rwa [hid] at h2

/-- WP for `slvs2_ball_sin_taylor` (fn 27): 10-term alternating Leibniz Taylor series for `sin`. -/
theorem slvs2_ball_sin_taylor_wp (Γ : Env)
    (hFromI64 : Γ.Has "slvs2_ball_from_i64" slvs2BallFromI64Spec)
    (hInv : Γ.Has "slvs_ball_inv" slvs2BallInvSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hErr : Γ.Has "slvs2_ball_err_from_abs" slvs2BallErrFromAbsSpec) :
    ∀ xs m Q X, slvs2BallSinTaylorSpec xs m Q X →
      Func.wp Γ slvs2_ball_sin_taylor.body xs m Q X := by
  dsimp [slvs2_ball_sin_taylor]
  rintro ⟨resPtr, uPtr, u2Ptr, workPtr, ⟨⟩⟩ m Q X
    ⟨wu, wu2, uq, wks, R, hWfU, hWfU2, huLt1, huEnc, hu2Enc, hLen, hMem, hQ⟩
  rcases wks with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hLen
  rw [fb64_arr3_unfold] at hMem
  unfold Func.wp slvs2_ball_sin_taylor_body
  obtain ⟨hld0, hok0, hld1, hok1, hld2, hok2, hm1⟩ := fb64Slot_copy (by fperm hMem :
    (Fb64Slot resPtr ⋆ Fb64WordAt uPtr wu ⋆ _) m)
  let m1 := storeMem (storeMem (storeMem m i64 resPtr wu.mid_m)
    i32 (resPtr + 8#64) wu.rad_m) i32 (resPtr + 12#64) wu.exp
  have hm1s : (Fb64Slot workPtr ⋆ Fb64WordAt uPtr wu ⋆
      (Fb64WordAt resPtr wu ⋆ Fb64WordAt u2Ptr wu2 ⋆
       Fb64WordAt (workPtr + 16#64) w1 ⋆ Fb64WordAt (workPtr + 32#64) w2 ⋆ R)) m1 := by
    have h := fb64WordAt_to_slot (by fperm hm1 : (Fb64WordAt workPtr w0 ⋆ _) m1)
    fperm h
  obtain ⟨hld3, hok3, hld4, hok4, hld5, hok5, hm2⟩ := fb64Slot_copy hm1s
  have hzAdd : workPtr + (0 : BitVec 64) * 16 = workPtr := by rw [m16_0, BitVec.add_zero]
  sym => fsteps_nogrp; ftactic =>
  refine ⟨_, hld0, hok0, ?_⟩; sym => fsteps_nogrp; ftactic =>
  refine ⟨_, hld1, hok1, ?_⟩; sym => fsteps_nogrp; ftactic =>
  refine ⟨_, hld2, hok2, ?_⟩; sym => fsteps_nogrp; ftactic =>
  rw [hzAdd]; refine ⟨_, hld3, hok3, ?_⟩; sym => fsteps_nogrp; ftactic =>
  rw [hzAdd]; refine ⟨_, hld4, hok4, ?_⟩; sym => fsteps_nogrp; ftactic =>
  rw [hzAdd]; refine ⟨_, hld5, hok5, ?_⟩; dsimp only
  floop_inv
    (inv := fun (j, ()) ml =>
      1 ≤ j.toNat ∧ j.toNat ≤ 10 ∧
      ∃ (wRes wt w1' w2' : Fb64Word),
        wRes.Wf ∧ wt.Wf ∧
        wRes.Encloses (CReal.ofRat (rtSinSum uq j.toNat)) ∧
        wt.Encloses (CReal.ofRat (uq ^ (2 * j.toNat - 1) / (natFact (2 * j.toNat - 1) : Rat))) ∧
        (Fb64WordAt resPtr wRes ⋆ Fb64WordAt uPtr wu ⋆ Fb64WordAt u2Ptr wu2 ⋆
          Fb64WordAt workPtr wt ⋆ Fb64WordAt (workPtr + 16#64) w1' ⋆
          Fb64WordAt (workPtr + 32#64) w2' ⋆ R) ml)
    (μ := fun (j, ()) => 10 - j.toNat)
  · fjump
    refine ⟨by decide, by decide, wu, wu, w1, w2, hWfU, hWfU, ?_, ?_,
      mem_cast_of hm2 (by fperm hm2)⟩
    · rw [show (1 : BitVec 64).toNat = 1 from rfl, rtSinSum_one]; exact huEnc
    · rw [show (1 : BitVec 64).toNat = 1 from rfl, show 2 * 1 - 1 = 1 by decide,
        Rat.pow_one, show (natFact 1 : Rat) = 1 from rfl, show uq / 1 = uq by grind]
      exact huEnc
  · rename_i ih hjGe hjLe wRes wt w1' w2' hwfR hwfT hREnc hTEnc hml
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hjLt : j.toNat < 10 := by
            have h : j < (10 : BitVec 64) := by assumption
            rw [BitVec.lt_def] at h
            have h10 : (10 : BitVec 64).toNat = 10 := rfl
            omega
          have hDenInt : (((2 : BitVec 64) * j) * ((2 : BitVec 64) * j + 1)).toInt =
              Int.ofNat ((2 * j.toNat) * (2 * j.toNat + 1)) := by
            have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
            have h2j : ((2 : BitVec 64) * j).toNat = 2 * j.toNat := by
              rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have h2j1 : ((2 : BitVec 64) * j + 1).toNat = 2 * j.toNat + 1 := by
              rw [BitVec.toNat_add, h2j, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hle : (2 * j.toNat) * (2 * j.toNat + 1) ≤ 18 * 19 :=
              Nat.mul_le_mul (by omega) (by omega)
            have hN : (((2 : BitVec 64) * j) * ((2 : BitVec 64) * j + 1)).toNat =
                (2 * j.toNat) * (2 * j.toNat + 1) := by
              rw [BitVec.toNat_mul, h2j, h2j1, Nat.mod_eq_of_lt (by omega)]
            rw [BitVec.toInt_eq_toNat_cond, hN]
            simp only [show 2 * ((2 * j.toNat) * (2 * j.toNat + 1)) < 2 ^ 64 by omega,
              ↓reduceIte, Int.ofNat_eq_natCast]
          have hDenPos : (CReal.ofRat (((2 * j.toNat) * (2 * j.toNat + 1) : Nat) : Rat)) ≠ 0 := by
            have h : (0 : CReal) < CReal.ofRat (((2 * j.toNat) * (2 * j.toNat + 1) : Nat) : Rat) :=
              (CReal.ofRat_lt_iff 0 _).mpr (Rat.natCast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
            exact h.2.symm
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
          refine hFromI64 _ _ _ _ ⟨_, fb64WordAt_to_slot (by fperm hml),
            fun wd md hwfD hDEnc hmd => ?_⟩
          rw [hDenInt, Int.ofNat_eq_natCast, Rat.intCast_natCast] at hDEnc
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_1, m16_2]
          refine hInv _ _ _ _ ⟨wd, _, fb64WordAt_reads hmd hwfD,
            fb64WordAt_to_slot (by fperm hmd), fun wi mi hwfI _ hIEnc hmi => ?_⟩
          have hInvEnc := hIEnc _ hDEnc hDenPos
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
          refine hMul _ _ _ _ ⟨wt, wu2, _, fb64WordAt_reads (by fperm hmi) hwfT,
            fb64WordAt_reads (by fperm hmi) hWfU2, fb64WordAt_to_slot (by fperm hmi),
            fun wp mp hwfP hPEnc hmp => ?_⟩
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2, m16_1]
          refine hMul _ _ _ _ ⟨wp, wi, _, fb64WordAt_reads hmp hwfP,
            fb64WordAt_reads (by fperm hmp) hwfI, fb64WordAt_to_slot (by fperm hmp),
            fun wt' mt' hwfT' hT'Enc hmt' => ?_⟩
          have hNextTerm : wt'.Encloses
              (CReal.ofRat (uq ^ (2 * j.toNat + 1) / (natFact (2 * j.toNat + 1) : Rat))) := by
            rw [← sin_term_step uq j.toNat hjGe]
            exact hT'Enc _ _ (hPEnc _ _ hTEnc hu2Enc) hInvEnc
          have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          dsimp only
          refine wp_join_state0 (α := Fb64Word)
            (Inv := fun wRes' mRes' =>
              wRes'.Wf ∧ wRes'.Encloses (CReal.ofRat (rtSinSum uq (j.toNat + 1))) ∧
              (Fb64WordAt resPtr wRes' ⋆ Fb64WordAt uPtr wu ⋆ Fb64WordAt u2Ptr wu2 ⋆
                Fb64WordAt workPtr wt' ⋆ Fb64WordAt (workPtr + 16#64) wi ⋆
                Fb64WordAt (workPtr + 32#64) wp ⋆ R) mRes')
            (fun _ wRes' mRes' ⟨hwfR', hNextSum, hmRes'⟩ =>
              ih (j + 1#64, ()) mRes' (by rw [hj1]; omega)
                ⟨by rw [hj1]; omega, by rw [hj1]; omega, wRes', wt', wi, wp, hwfR', hwfT',
                  by rw [hj1]; exact hNextSum,
                  by rw [hj1, show 2 * (j.toNat + 1) - 1 = 2 * j.toNat + 1 by omega]
                     exact hNextTerm,
                  hmRes'⟩)
            (fun Jm hJm => ?_)
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hodd := bv64_and1_odd hc
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine hSub _ _ _ _ ⟨wRes, wt', _, fb64WordAt_reads (by fperm hmt') hwfR,
                  fb64WordAt_reads hmt' hwfT', fb64WordAt_to_slot (by fperm hmt'),
                  fun wRes' mRes' hwfR' hR'Enc hmRes' => ?_⟩
                refine hJm wRes' mRes' ⟨hwfR', ?_, by fperm hmRes'⟩
                rw [← rtSinSum_succ_odd uq j.toNat hodd]
                exact hR'Enc _ _ hREnc hNextTerm
            · ftactic =>
                have hev := bv64_and1_even hc
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine hAdd _ _ _ _ ⟨wRes, wt', _, fb64WordAt_reads (by fperm hmt') hwfR,
                  fb64WordAt_reads hmt' hwfT', fb64WordAt_to_slot (by fperm hmt'),
                  fun wRes' mRes' hwfR' hR'Enc hmRes' => ?_⟩
                refine hJm wRes' mRes' ⟨hwfR', ?_, by fperm hmRes'⟩
                rw [← rtSinSum_succ_even uq j.toNat hev]
                exact hR'Enc _ _ hREnc hNextTerm
      · ftactic =>
          have hj10 : j.toNat = 10 := by
            have hnot : ¬ j < (10 : BitVec 64) := by assumption
            rw [BitVec.lt_def] at hnot
            have h10 : (10 : BitVec 64).toNat = 10 := rfl
            omega
          rw [hj10] at hREnc hTEnc
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
          refine hFromI64 _ _ _ _ ⟨_, fb64WordAt_to_slot (by fperm hml),
            fun wd md hwfD hDEnc hmd => ?_⟩
          have h420 : ((420#64 : BitVec 64).toInt : Rat) =
              (((2 * 10) * (2 * 10 + 1) : Nat) : Rat) := by decide
          rw [h420] at hDEnc
          have h420Ne : CReal.ofRat (((2 * 10) * (2 * 10 + 1) : Nat) : Rat) ≠ 0 := by
            have h : (0 : CReal) < CReal.ofRat (((2 * 10) * (2 * 10 + 1) : Nat) : Rat) :=
              (CReal.ofRat_lt_iff 0 _).mpr (by decide)
            exact h.2.symm
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_1, m16_2]
          refine hInv _ _ _ _ ⟨wd, _, fb64WordAt_reads hmd hwfD,
            fb64WordAt_to_slot (by fperm hmd), fun wi mi hwfI _ hIEnc hmi => ?_⟩
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
          refine hMul _ _ _ _ ⟨wt, wu2, _, fb64WordAt_reads (by fperm hmi) hwfT,
            fb64WordAt_reads (by fperm hmi) hWfU2, fb64WordAt_to_slot (by fperm hmi),
            fun wp mp hwfP hPEnc hmp => ?_⟩
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2, m16_1]
          refine hMul _ _ _ _ ⟨wp, wi, _, fb64WordAt_reads hmp hwfP,
            fb64WordAt_reads (by fperm hmp) hwfI, fb64WordAt_to_slot (by fperm hmp),
            fun wt10 mt10 hwfT10 hT10Enc hmt10 => ?_⟩
          have hTailTerm : wt10.Encloses (CReal.ofRat (uq ^ 21 / (natFact 21 : Rat))) := by
            have hst := sin_term_step uq 10 (by decide)
            rw [← hst]
            exact hT10Enc _ _ (hPEnc _ _ hTEnc hu2Enc) (hIEnc _ hDEnc h420Ne)
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
          refine hErr _ _ _ _ ⟨wt10, _, fb64WordAt_reads hmt10 hwfT10,
            fb64WordAt_to_slot (by fperm hmt10), fun we me hwfE hEEnc hme => ?_⟩
          have hRemEnc : we.Encloses (cSin (CReal.ofRat uq) - CReal.ofRat (rtSinSum uq 10)) :=
            hEEnc _ _ hTailTerm (slvs2_sin_taylor_tail huLt1)
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
          refine hAdd _ _ _ _ ⟨wRes, we, _, fb64WordAt_reads (by fperm hme) hwfR,
            fb64WordAt_reads hme hwfE, fb64WordAt_to_slot (by fperm hme),
            fun wOut mOut hwfOut hOutEnc hmOut => ?_⟩
          have hSinEnc : wOut.Encloses (cSin (CReal.ofRat uq)) := by
            rw [show cSin (CReal.ofRat uq) =
              CReal.ofRat (rtSinSum uq 10) +
                (cSin (CReal.ofRat uq) - CReal.ofRat (rtSinSum uq 10)) by grind]
            exact hOutEnc _ _ hREnc hRemEnc
          refine hQ wOut [wt10, wi, we] mOut hwfOut rfl hSinEnc ?_
          rw [fb64_arr3_unfold]; fperm hmOut

/-- WP for `slvs2_ball_cos_taylor` (fn 28): 10-term alternating Leibniz Taylor series for `cos`. -/
theorem slvs2_ball_cos_taylor_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hFromI64 : Γ.Has "slvs2_ball_from_i64" slvs2BallFromI64Spec)
    (hInv : Γ.Has "slvs_ball_inv" slvs2BallInvSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hErr : Γ.Has "slvs2_ball_err_from_abs" slvs2BallErrFromAbsSpec) :
    ∀ xs m Q X, slvs2BallCosTaylorSpec xs m Q X →
      Func.wp Γ slvs2_ball_cos_taylor.body xs m Q X := by
  dsimp [slvs2_ball_cos_taylor]
  rintro ⟨resPtr, u2Ptr, workPtr, ⟨⟩⟩ m Q X
    ⟨wu2, uq, wks, R, hWfU2, huLt1, hu2Enc, hLen, hMem, hQ⟩
  rcases wks with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hLen
  rw [fb64_arr3_unfold] at hMem
  unfold Func.wp slvs2_ball_cos_taylor_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hFromF64 _ _ _ _ ⟨_, by fperm hMem, fun wInitR m1 hwfIR hIR _ hm1 => ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hFromF64 _ _ _ _ ⟨_, fb64WordAt_to_slot (by fperm hm1),
            fun wInitT m2 hwfIT hIT _ hm2 => ?_⟩
          have hOneR : wInitR.Encloses (CReal.ofRat 1) := by
            have := hIR f64_one_enc.1; rwa [f64_one_enc.2] at this
          have hOneT : wInitT.Encloses (CReal.ofRat 1) := by
            have := hIT f64_one_enc.1; rwa [f64_one_enc.2] at this
          dsimp only
          floop_inv
            (inv := fun (j, ()) ml =>
              1 ≤ j.toNat ∧ j.toNat ≤ 10 ∧
              ∃ (wRes wt w1' w2' : Fb64Word),
                wRes.Wf ∧ wt.Wf ∧
                wRes.Encloses (CReal.ofRat (rtCosSum uq j.toNat)) ∧
                wt.Encloses
                  (CReal.ofRat (uq ^ (2 * (j.toNat - 1)) / (natFact (2 * (j.toNat - 1)) : Rat))) ∧
                (Fb64WordAt resPtr wRes ⋆ Fb64WordAt u2Ptr wu2 ⋆
                  Fb64WordAt workPtr wt ⋆ Fb64WordAt (workPtr + 16#64) w1' ⋆
                  Fb64WordAt (workPtr + 32#64) w2' ⋆ R) ml)
            (μ := fun (j, ()) => 10 - j.toNat)
          · fjump
            refine ⟨by decide, by decide, wInitR, wInitT, w1, w2, hwfIR, hwfIT, ?_, ?_,
              by fperm hm2⟩
            · rw [show (1 : BitVec 64).toNat = 1 from rfl, rtCosSum_one]; exact hOneR
            · rw [show (1 : BitVec 64).toNat = 1 from rfl, show 2 * (1 - 1) = 0 by decide,
                Rat.pow_zero, show (natFact 0 : Rat) = 1 from rfl, show (1 : Rat) / 1 = 1 by grind]
              exact hOneT
          · rename_i ih hjGe hjLe wRes wt w1' w2' hwfR hwfT hREnc hTEnc hml
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hjLt : j.toNat < 10 := by
                    have h : j < (10 : BitVec 64) := by assumption
                    rw [BitVec.lt_def] at h
                    have h10 : (10 : BitVec 64).toNat = 10 := rfl
                    omega
                  have hDenInt : (((2 : BitVec 64) * j - 1) * ((2 : BitVec 64) * j)).toInt =
                      Int.ofNat ((2 * j.toNat - 1) * (2 * j.toNat)) := by
                    have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
                    have h2j : ((2 : BitVec 64) * j).toNat = 2 * j.toNat := by
                      rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    have h2j1 : ((2 : BitVec 64) * j - 1).toNat = 2 * j.toNat - 1 := by
                      rw [BitVec.toNat_sub, h2j, show (1 : BitVec 64).toNat = 1 from rfl]
                      have : 2 ^ 64 - 1 + 2 * j.toNat = 2 ^ 64 + (2 * j.toNat - 1) := by omega
                      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                    have hle : (2 * j.toNat - 1) * (2 * j.toNat) ≤ 17 * 18 :=
                      Nat.mul_le_mul (by omega) (by omega)
                    have hN : (((2 : BitVec 64) * j - 1) * ((2 : BitVec 64) * j)).toNat =
                        (2 * j.toNat - 1) * (2 * j.toNat) := by
                      rw [BitVec.toNat_mul, h2j1, h2j, Nat.mod_eq_of_lt (by omega)]
                    rw [BitVec.toInt_eq_toNat_cond, hN]
                    simp only [show 2 * ((2 * j.toNat - 1) * (2 * j.toNat)) < 2 ^ 64 by omega,
                      ↓reduceIte, Int.ofNat_eq_natCast]
                  have hDenPos :
                      (CReal.ofRat (((2 * j.toNat - 1) * (2 * j.toNat) : Nat) : Rat)) ≠ 0 := by
                    have h : (0 : CReal) <
                        CReal.ofRat (((2 * j.toNat - 1) * (2 * j.toNat) : Nat) : Rat) :=
                      (CReal.ofRat_lt_iff 0 _).mpr
                        (Rat.natCast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
                    exact h.2.symm
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
                  refine hFromI64 _ _ _ _ ⟨_, fb64WordAt_to_slot (by fperm hml),
                    fun wd md hwfD hDEnc hmd => ?_⟩
                  rw [hDenInt, Int.ofNat_eq_natCast, Rat.intCast_natCast] at hDEnc
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_1, m16_2]
                      refine hInv _ _ _ _ ⟨wd, _, fb64WordAt_reads hmd hwfD,
                        fb64WordAt_to_slot (by fperm hmd), fun wi mi hwfI _ hIEnc hmi => ?_⟩
                      have hInvEnc := hIEnc _ hDEnc hDenPos
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
                          refine hMul _ _ _ _ ⟨wt, wu2, _, fb64WordAt_reads (by fperm hmi) hwfT,
                            fb64WordAt_reads (by fperm hmi) hWfU2,
                            fb64WordAt_to_slot (by fperm hmi),
                            fun wp mp hwfP hPEnc hmp => ?_⟩
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2, m16_1]
                              refine hMul _ _ _ _ ⟨wp, wi, _, fb64WordAt_reads hmp hwfP,
                                fb64WordAt_reads (by fperm hmp) hwfI,
                                fb64WordAt_to_slot (by fperm hmp),
                                fun wt' mt' hwfT' hT'Enc hmt' => ?_⟩
                              have hNextTerm : wt'.Encloses
                                  (CReal.ofRat (uq ^ (2 * j.toNat) /
                                    (natFact (2 * j.toNat) : Rat))) := by
                                rw [← cos_term_step uq j.toNat hjGe]
                                exact hT'Enc _ _ (hPEnc _ _ hTEnc hu2Enc) hInvEnc
                              have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              dsimp only
                              refine wp_join_state0 (α := Fb64Word)
                                (Inv := fun wRes' mRes' =>
                                  wRes'.Wf ∧
                                  wRes'.Encloses (CReal.ofRat (rtCosSum uq (j.toNat + 1))) ∧
                                  (Fb64WordAt resPtr wRes' ⋆ Fb64WordAt u2Ptr wu2 ⋆
                                    Fb64WordAt workPtr wt' ⋆ Fb64WordAt (workPtr + 16#64) wi ⋆
                                    Fb64WordAt (workPtr + 32#64) wp ⋆ R) mRes')
                                (fun _ wRes' mRes' ⟨hwfR', hNextSum, hmRes'⟩ =>
                                  ih (j + 1#64, ()) mRes' (by rw [hj1]; omega)
                                    ⟨by rw [hj1]; omega, by rw [hj1]; omega, wRes', wt', wi, wp,
                                      hwfR', hwfT', by rw [hj1]; exact hNextSum,
                                      by rw [hj1, show j.toNat + 1 - 1 = j.toNat by omega]
                                         exact hNextTerm,
                                      hmRes'⟩)
                                (fun Jm hJm => ?_)
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hodd := bv64_and1_odd hc
                                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                    refine hSub _ _ _ _ ⟨wRes, wt', _,
                                      fb64WordAt_reads (by fperm hmt') hwfR,
                                      fb64WordAt_reads hmt' hwfT',
                                      fb64WordAt_to_slot (by fperm hmt'),
                                      fun wRes' mRes' hwfR' hR'Enc hmRes' => ?_⟩
                                    refine hJm wRes' mRes' ⟨hwfR', ?_, by fperm hmRes'⟩
                                    rw [← rtCosSum_succ_odd uq j.toNat hodd]
                                    exact hR'Enc _ _ hREnc hNextTerm
                                · ftactic =>
                                    have hev := bv64_and1_even hc
                                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                    refine hAdd _ _ _ _ ⟨wRes, wt', _,
                                      fb64WordAt_reads (by fperm hmt') hwfR,
                                      fb64WordAt_reads hmt' hwfT',
                                      fb64WordAt_to_slot (by fperm hmt'),
                                      fun wRes' mRes' hwfR' hR'Enc hmRes' => ?_⟩
                                    refine hJm wRes' mRes' ⟨hwfR', ?_, by fperm hmRes'⟩
                                    rw [← rtCosSum_succ_even uq j.toNat hev]
                                    exact hR'Enc _ _ hREnc hNextTerm
              · ftactic =>
                  have hj10 : j.toNat = 10 := by
                    have hnot : ¬ j < (10 : BitVec 64) := by assumption
                    rw [BitVec.lt_def] at hnot
                    have h10 : (10 : BitVec 64).toNat = 10 := rfl
                    omega
                  rw [hj10] at hREnc hTEnc
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
                  refine hFromI64 _ _ _ _ ⟨_, fb64WordAt_to_slot (by fperm hml),
                    fun wd md hwfD hDEnc hmd => ?_⟩
                  have h380 : ((380#64 : BitVec 64).toInt : Rat) =
                      (((2 * 10 - 1) * (2 * 10) : Nat) : Rat) := by decide
                  rw [h380] at hDEnc
                  have h380Ne : CReal.ofRat (((2 * 10 - 1) * (2 * 10) : Nat) : Rat) ≠ 0 := by
                    have h : (0 : CReal) < CReal.ofRat (((2 * 10 - 1) * (2 * 10) : Nat) : Rat) :=
                      (CReal.ofRat_lt_iff 0 _).mpr (by decide)
                    exact h.2.symm
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_1, m16_2]
                      refine hInv _ _ _ _ ⟨wd, _, fb64WordAt_reads hmd hwfD,
                        fb64WordAt_to_slot (by fperm hmd), fun wi mi hwfI _ hIEnc hmi => ?_⟩
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
                          refine hMul _ _ _ _ ⟨wt, wu2, _, fb64WordAt_reads (by fperm hmi) hwfT,
                            fb64WordAt_reads (by fperm hmi) hWfU2,
                            fb64WordAt_to_slot (by fperm hmi),
                            fun wp mp hwfP hPEnc hmp => ?_⟩
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2, m16_1]
                              refine hMul _ _ _ _ ⟨wp, wi, _, fb64WordAt_reads hmp hwfP,
                                fb64WordAt_reads (by fperm hmp) hwfI,
                                fb64WordAt_to_slot (by fperm hmp),
                                fun wt10 mt10 hwfT10 hT10Enc hmt10 => ?_⟩
                              have hTailTerm : wt10.Encloses
                                  (CReal.ofRat (uq ^ 20 / (natFact 20 : Rat))) := by
                                have hst := cos_term_step uq 10 (by decide)
                                rw [← hst]
                                exact hT10Enc _ _ (hPEnc _ _ hTEnc hu2Enc) (hIEnc _ hDEnc h380Ne)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
                                  refine hErr _ _ _ _ ⟨wt10, _, fb64WordAt_reads hmt10 hwfT10,
                                    fb64WordAt_to_slot (by fperm hmt10),
                                    fun we me hwfE hEEnc hme => ?_⟩
                                  have hRemEnc : we.Encloses
                                      (cCos (CReal.ofRat uq) - CReal.ofRat (rtCosSum uq 10)) :=
                                    hEEnc _ _ hTailTerm (slvs2_cos_taylor_tail huLt1)
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
                                      refine hAdd _ _ _ _ ⟨wRes, we, _,
                                        fb64WordAt_reads (by fperm hme) hwfR,
                                        fb64WordAt_reads hme hwfE,
                                        fb64WordAt_to_slot (by fperm hme),
                                        fun wOut mOut hwfOut hOutEnc hmOut => ?_⟩
                                      have hCosEnc : wOut.Encloses (cCos (CReal.ofRat uq)) := by
                                        rw [show cCos (CReal.ofRat uq) =
                                          CReal.ofRat (rtCosSum uq 10) +
                                            (cCos (CReal.ofRat uq) -
                                              CReal.ofRat (rtCosSum uq 10)) by grind]
                                        exact hOutEnc _ _ hREnc hRemEnc
                                      refine hQ wOut [wt10, wi, we] mOut hwfOut rfl hCosEnc ?_
                                      rw [fb64_arr3_unfold]; fperm hmOut

/-- WP for `slvs2_ball_sin_cos_core` (fn 29). -/
theorem slvs2_ball_sin_cos_core_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hNeg : Γ.Has "brep_fb64_neg" brepFb64NegSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hSqr : Γ.Has "brep_fb64_sqr" brepFb64SqrSpec)
    (hPackS : Γ.Has "slvs2_ball_pack_signed" slvs2BallPackSignedSpec)
    (hUnit : Γ.Has "slvs2_ball_unit_interval" slvs2BallUnitIntervalSpec)
    (hMidLt : Γ.Has "slvs2_ball_mid_lt_pow2" slvs2BallMidLtPow2Spec)
    (hRadLt : Γ.Has "slvs2_ball_rad_lt_pow2" slvs2BallRadLtPow2Spec)
    (hFloor : Γ.Has "slvs2_ball_mid_floor_i64" slvs2BallMidFloorI64Spec)
    (hReduce : Γ.Has "slvs2_ball_sin_cos_reduce" slvs2BallSinCosReduceSpec)
    (hSinT : Γ.Has "slvs2_ball_sin_taylor" slvs2BallSinTaylorSpec)
    (hCosT : Γ.Has "slvs2_ball_cos_taylor" slvs2BallCosTaylorSpec) :
    ∀ xs m Q X, slvs2BallSinCosCoreSpec xs m Q X →
      Func.wp Γ slvs2_ball_sin_cos_core.body xs m Q X := by
  dsimp [slvs2_ball_sin_cos_core]
  rintro ⟨sPtr, cPtr, xPtr, wPtr, ⟨⟩⟩ m Q X ⟨wx, wks, R, hWfX, hLen, hMem, hQ⟩
  have hRX0 := fb64WordAt_reads (by fperm hMem) hWfX
  have hFallback : ∀ (wks' : List Fb64Word) (m0 : Mem 64), wks'.length = 13 →
      (Fb64Slot sPtr ⋆ Fb64Slot cPtr ⋆ Fb64WordAt xPtr wx ⋆ Slvs2Fb64ArrayAt wPtr wks' ⋆ R) m0 →
      wp Γ Q X (Expr.call (as := [i64]) (bs := []) "slvs2_ball_unit_interval"
        (Arg.var sPtr, ()) fun _ =>
        Expr.call (as := [i64]) (bs := []) "slvs2_ball_unit_interval" (Arg.var cPtr, ()) fun _ =>
          Expr.ret ()) m0 := by
    intro wks' m0 hL0 hm0
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hUnit _ _ _ _ ⟨_, by fperm hm0, fun ws m1 hwfS hS _ hm1 => ?_⟩
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hUnit _ _ _ _ ⟨_, by fperm hm1, fun wc m2 hwfC _ hC hm2 => ?_⟩
    exact hQ ws wc wks' m2 hwfS hwfC hL0 (fun x _ => ⟨hS x, hC x⟩) (by fperm hm2)
  unfold Func.wp slvs2_ball_sin_cos_core_body
  sym => fsteps_nogrp; ftactic =>
  refine ⟨_, hRX0.2.1, ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hIndet _ _ _ _ ⟨_, by fperm hMem, fun ws m1 hwfS hSE hm1 => ?_⟩
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hIndet _ _ _ _ ⟨_, by fperm hm1, fun wc m2 hwfC hCE hm2 => ?_⟩
        exact hQ ws wc wks m2 hwfS hwfC hLen (fun x _ => ⟨hSE _, hCE _⟩) (by fperm hm2)
    · ftactic =>
        have hxFin : wx.rad_m ≠ fb64IndetRad := hc
        obtain ⟨hxExpBd, hxExpSe⟩ := fb64_exp_le_2p40 hWfX hxFin
        refine wp_join0_unit (fun _ => hFallback wks m hLen hMem) (fun J0 hJ0 => ?_)
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hMidLt _ _ _ _ ⟨wx, _, hRX0, hMem, fun bMid _ _ => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact hJ0
          · ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hRadLt _ _ _ _ ⟨wx, _, hRX0, hMem, fun bRad _ => ?_⟩
              sym =>
                fsteps_nogrp
                · ftactic => exact hJ0
                · ftactic =>
                    rcases wks with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
                      _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12,
                      _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hLen
                    rw [fb64_arr13_unfold] at hMem
                    refine ⟨_, hRX0.1, ?_⟩; sym => fsteps_nogrp; ftactic =>
                    refine ⟨_, hRX0.2.2.1, ?_⟩; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine hPackS _ _ _ _ ⟨_, hxExpBd, fb64WordAt_to_slot (by fperm hMem),
                      fun wxm m1 hwfXm hXmEnc hm1 => ?_⟩
                    have hXmPoint : wxm.Encloses
                        (CReal.ofRat (dyadicVal wx.mid_m.toInt wx.exp.toInt)) := by
                      have h := hXmEnc (CReal.ofRat (dyadicVal wx.mid_m.toInt wx.exp.toInt))
                      have hzN : (0 : BitVec 64).toNat = 0 := rfl
                      have h0z : Int.ofNat 0 = 0 := rfl
                      rw [hxExpSe, hzN, h0z, Int.sub_zero, Int.add_zero] at h
                      exact h (CReal.le_refl _) (CReal.le_refl _)
                    have hRX1 := fb64WordAt_reads (by fperm hm1) hWfX
                    sym => fsteps_nogrp; ftactic =>
                    refine ⟨_, hRX1.2.1, ?_⟩; sym => fsteps_nogrp; ftactic =>
                    refine ⟨_, hRX1.2.2.1, ?_⟩; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_1]
                    refine hPack _ _ _ _ ⟨_, hxExpBd, fb64WordAt_to_slot (by fperm hm1),
                      fun wxr m2 hwfXr hXrEnc hm2 => ?_⟩
                    have hXrBall : ∀ δ : CReal,
                        CReal.ofRat (-dyadicVal (Int.ofNat wx.rad_m.toNat) wx.exp.toInt) ≤ δ →
                        δ ≤ CReal.ofRat (dyadicVal (Int.ofNat wx.rad_m.toNat) wx.exp.toInt) →
                        wxr.Encloses δ := by
                      intro δ h1 h2
                      have h := hXrEnc δ
                      have hneF : ¬ ((0 : BitVec 64) ≠ 0#64) := fun hf => hf rfl
                      have hzN : (0 : BitVec 64).toNat = 0 := rfl
                      have h0z : Int.ofNat 0 = 0 := rfl
                      rw [ite_eq_right hneF, hzN, h0z, Int.zero_sub, Int.zero_add,
                        bv32_setWidth64_toNat_sc, hxExpSe, slvs_dyadicVal_neg] at h
                      exact h h1 h2
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
                    refine hPackS _ _ _ _ ⟨_, by decide, fb64WordAt_to_slot (by fperm hm2),
                      fun w2a m3 hwf2a _ hm3 => ?_⟩
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_3, m16_2]
                    refine hMul _ _ _ _ ⟨wxm, w2a, _, fb64WordAt_reads (by fperm hm3) hwfXm,
                      fb64WordAt_reads hm3 hwf2a, fb64WordAt_to_slot (by fperm hm3),
                      fun w3a m4 hwf3a _ hm4 => ?_⟩
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_2]
                    refine hFromF64 _ _ _ _ ⟨_, fb64WordAt_to_slot (by fperm hm4),
                      fun w2b m5 hwf2b _ _ hm5 => ?_⟩
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_4, m16_3, m16_2]
                    refine hAdd _ _ _ _ ⟨w3a, w2b, _, fb64WordAt_reads (by fperm hm5) hwf3a,
                      fb64WordAt_reads hm5 hwf2b, fb64WordAt_to_slot (by fperm hm5),
                      fun w4a m6 hwf4a _ hm6 => ?_⟩
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_4]
                    refine hFloor _ _ _ _ ⟨w4a, _, fb64WordAt_reads hm6 hwf4a, hm6, fun k => ?_⟩
                    have ha1 : wPtr + 80#64 + 16#64 = wPtr + 96#64 := by rw [BitVec.add_assoc]; rfl
                    have ha2 : wPtr + 80#64 + 32#64 = wPtr + 112#64 := by rw [BitVec.add_assoc]; rfl
                    have hRedMem : (Fb64Slot (wPtr + 64#64) ⋆ Fb64WordAt wPtr wxm ⋆
                        Slvs2Fb64ArrayAt (wPtr + 80#64) [w5, w6, w7] ⋆
                        (Fb64Slot sPtr ⋆ Fb64Slot cPtr ⋆ Fb64WordAt xPtr wx ⋆
                         Fb64WordAt (wPtr + 16#64) wxr ⋆ Fb64WordAt (wPtr + 32#64) w2b ⋆
                         Fb64WordAt (wPtr + 48#64) w3a ⋆ Fb64WordAt (wPtr + 128#64) w8 ⋆
                         Fb64WordAt (wPtr + 144#64) w9 ⋆ Fb64WordAt (wPtr + 160#64) w10 ⋆
                         Fb64WordAt (wPtr + 176#64) w11 ⋆
                         Fb64WordAt (wPtr + 192#64) w12 ⋆ R)) m6 := by
                      rw [fb64_arr3_unfold, ha1, ha2]
                      have h := fb64WordAt_to_slot
                        (by fperm hm6 : (Fb64WordAt (wPtr + 64#64) w4a ⋆ _) m6)
                      fperm h
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_4, m16_5]
                    refine hReduce _ _ _ _ ⟨wxm, [w5, w6, w7], _, hwfXm, rfl, hRedMem,
                      fun wr wRed m7 hwfR hRedL hREnc hm7 => ?_⟩
                    rcases wRed with _ | ⟨w5', _ | ⟨w6', _ | ⟨w7', _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hRedL
                    rw [fb64_arr3_unfold, ha1, ha2] at hm7
                    have hRR7 := fb64WordAt_reads (by fperm hm7) hwfR
                    have hFb7 : wp Γ Q X (Expr.call (as := [i64]) (bs := [])
                        "slvs2_ball_unit_interval" (Arg.var sPtr, PUnit.unit) fun _ =>
                        Expr.call (as := [i64]) (bs := []) "slvs2_ball_unit_interval"
                        (Arg.var cPtr, PUnit.unit) fun _ => Expr.ret (rs := []) PUnit.unit) m7 :=
                      hFallback [wxm, wxr, w2b, w3a, wr, w5', w6', w7', w8, w9, w10, w11, w12]
                        m7 rfl (by rw [fb64_arr13_unfold]; fperm hm7)
                    refine wp_join0_unit (fun _ => hFb7) (fun J1 hJ1 => ?_)
                    sym => fsteps_nogrp; ftactic =>
                    rw [m16_4]; refine ⟨_, hRR7.2.1, ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hJ1
                      ftactic =>
                      have hrFin : wr.rad_m ≠ fb64IndetRad := hc
                      obtain ⟨hrExpBd, hrExpSe⟩ := fb64_exp_le_2p40 hwfR hrFin
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_4]
                      refine hMidLt _ _ _ _ ⟨wr, _, hRR7, hm7, fun bMidR hb01 hMidR1 => ?_⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hJ1
                        ftactic =>
                        have huqLt1 : (dyadicVal wr.mid_m.toInt wr.exp.toInt).abs < 1 :=
                          hMidR1 rfl (by
                            rcases hb01 with h0 | h1
                            · exact absurd h0 hc
                            · exact h1)
                        let uq : Rat := dyadicVal wr.mid_m.toInt wr.exp.toInt
                        rw [m16_4]; refine ⟨_, hRR7.1, ?_⟩; sym => fsteps_nogrp; ftactic =>
                        rw [m16_4]; refine ⟨_, hRR7.2.2.1, ?_⟩; sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_5]
                        refine hPackS _ _ _ _ ⟨_, hrExpBd, fb64WordAt_to_slot (by fperm hm7),
                          fun wu m8 hwfU hUEnc hm8 => ?_⟩
                        have hUPoint : wu.Encloses (CReal.ofRat uq) := by
                          have h := hUEnc (CReal.ofRat uq)
                          have hzN : (0 : BitVec 64).toNat = 0 := rfl
                          have h0z : Int.ofNat 0 = 0 := rfl
                          rw [hrExpSe, hzN, h0z, Int.sub_zero, Int.add_zero] at h
                          exact h (CReal.le_refl _) (CReal.le_refl _)
                        have hRR8 := fb64WordAt_reads (by fperm hm8) hwfR
                        sym => fsteps_nogrp; ftactic =>
                        rw [m16_4]; refine ⟨_, hRR8.2.1, ?_⟩; sym => fsteps_nogrp; ftactic =>
                        rw [m16_4]; refine ⟨_, hRR8.2.2.1, ?_⟩; sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_6]
                        refine hPack _ _ _ _ ⟨_, hrExpBd, fb64WordAt_to_slot (by fperm hm8),
                          fun wrr m9 hwfRr hRrEnc hm9 => ?_⟩
                        have hRrBall : ∀ δ : CReal,
                            CReal.ofRat (-dyadicVal (Int.ofNat wr.rad_m.toNat) wr.exp.toInt) ≤ δ →
                            δ ≤ CReal.ofRat (dyadicVal (Int.ofNat wr.rad_m.toNat) wr.exp.toInt) →
                            wrr.Encloses δ := by
                          intro δ h1 h2
                          have h := hRrEnc δ
                          have hneF : ¬ ((0 : BitVec 64) ≠ 0#64) := fun hf => hf rfl
                          have hzN : (0 : BitVec 64).toNat = 0 := rfl
                          have h0z : Int.ofNat 0 = 0 := rfl
                          rw [ite_eq_right hneF, hzN, h0z, Int.zero_sub, Int.zero_add,
                            bv32_setWidth64_toNat_sc, hrExpSe, slvs_dyadicVal_neg] at h
                          exact h h1 h2
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_7, m16_5]
                        refine hSqr _ _ _ _ ⟨wu, _, fb64WordAt_reads (by fperm hm9) hwfU,
                          fb64WordAt_to_slot (by fperm hm9), fun wu2 m10 hwfU2 hU2Enc hm10 => ?_⟩
                        have hU2Point : wu2.Encloses (CReal.ofRat (uq * uq)) := by
                          rw [CReal.ofRat_mul]; exact hU2Enc _ hUPoint
                        have ha3 : wPtr + 160#64 + 16#64 = wPtr + 176#64 := by
                          rw [BitVec.add_assoc]; rfl
                        have ha4 : wPtr + 160#64 + 32#64 = wPtr + 192#64 := by
                          rw [BitVec.add_assoc]; rfl
                        have hSinTMem : (Fb64Slot (wPtr + 128#64) ⋆
                            Fb64WordAt (wPtr + 80#64) wu ⋆ Fb64WordAt (wPtr + 112#64) wu2 ⋆
                            Slvs2Fb64ArrayAt (wPtr + 160#64) [w10, w11, w12] ⋆
                            (Fb64Slot sPtr ⋆ Fb64Slot cPtr ⋆ Fb64WordAt xPtr wx ⋆
                             Fb64WordAt wPtr wxm ⋆ Fb64WordAt (wPtr + 16#64) wxr ⋆
                             Fb64WordAt (wPtr + 32#64) w2b ⋆ Fb64WordAt (wPtr + 48#64) w3a ⋆
                             Fb64WordAt (wPtr + 64#64) wr ⋆ Fb64WordAt (wPtr + 96#64) wrr ⋆
                             Fb64WordAt (wPtr + 144#64) w9 ⋆ R)) m10 := by
                          rw [fb64_arr3_unfold, ha3, ha4]
                          have h := fb64WordAt_to_slot (by fperm hm10 :
                            (Fb64WordAt (wPtr + 128#64) w8 ⋆ _) m10)
                          fperm h
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        rw [m16_8, m16_5, m16_7, m16_10]
                        refine hSinT _ _ _ _ ⟨wu, wu2, uq, [w10, w11, w12], _,
                          hwfU, hwfU2, huqLt1, hUPoint, hU2Point, rfl, hSinTMem,
                          fun wSinU wT1 m11 hwfSU hT1L hSUEnc hm11 => ?_⟩
                        have hCosTMem : (Fb64Slot (wPtr + 144#64) ⋆
                            Fb64WordAt (wPtr + 112#64) wu2 ⋆
                            Slvs2Fb64ArrayAt (wPtr + 160#64) wT1 ⋆
                            (Fb64Slot sPtr ⋆ Fb64Slot cPtr ⋆ Fb64WordAt xPtr wx ⋆
                             Fb64WordAt wPtr wxm ⋆ Fb64WordAt (wPtr + 16#64) wxr ⋆
                             Fb64WordAt (wPtr + 32#64) w2b ⋆ Fb64WordAt (wPtr + 48#64) w3a ⋆
                             Fb64WordAt (wPtr + 64#64) wr ⋆ Fb64WordAt (wPtr + 80#64) wu ⋆
                             Fb64WordAt (wPtr + 96#64) wrr ⋆
                             Fb64WordAt (wPtr + 128#64) wSinU ⋆ R)) m11 := by
                          have h := fb64WordAt_to_slot (by fperm hm11 :
                            (Fb64WordAt (wPtr + 144#64) w9 ⋆ _) m11)
                          fperm h
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        rw [m16_9, m16_7, m16_10]
                        refine hCosT _ _ _ _ ⟨wu2, uq, wT1, _, hwfU2, huqLt1,
                          hU2Point, hT1L, hCosTMem,
                          fun wCosU wT2 m12 hwfCU hT2L hCUEnc hm12 => ?_⟩
                        rcases wT2 with _ | ⟨w10', _ | ⟨w11', _ | ⟨w12', _ | ⟨_, _⟩⟩⟩⟩ <;>
                          simp at hT2L
                        rw [fb64_arr3_unfold, ha3, ha4] at hm12
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_8, m16_6]
                        refine hAdd _ _ _ _ ⟨wSinU, wrr, _,
                          fb64WordAt_reads (by fperm hm12) hwfSU,
                          fb64WordAt_reads (by fperm hm12) hwfRr,
                          fb64WordAt_to_slot (by fperm hm12),
                          fun wSR m13 hwfSR hSREnc hm13 => ?_⟩
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_9, m16_6]
                        refine hAdd _ _ _ _ ⟨wCosU, wrr, _,
                          fb64WordAt_reads (by fperm hm13) hwfCU,
                          fb64WordAt_reads (by fperm hm13) hwfRr,
                          fb64WordAt_to_slot (by fperm hm13),
                          fun wCR m14 hwfCR hCREnc hm14 => ?_⟩
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_8, m16_1]
                        refine hAdd _ _ _ _ ⟨wSR, wxr, _,
                          fb64WordAt_reads (by fperm hm14) hwfSR,
                          fb64WordAt_reads (by fperm hm14) hwfXr,
                          fb64WordAt_to_slot (by fperm hm14),
                          fun wSX m15 hwfSX hSXEnc hm15 => ?_⟩
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_9, m16_1]
                        refine hAdd _ _ _ _ ⟨wCR, wxr, _,
                          fb64WordAt_reads (by fperm hm15) hwfCR,
                          fb64WordAt_reads (by fperm hm15) hwfXr,
                          fb64WordAt_to_slot (by fperm hm15),
                          fun wCX m16 hwfCX hCXEnc hm16 => ?_⟩
                        have hWiden := slvs2_sin_cos_widen_encloses hxFin hrFin
                          (hREnc _ hXmPoint) hSUEnc hCUEnc hRrBall hXrBall
                          hSREnc hCREnc hSXEnc hCXEnc
                        have hq4Mod := bv64_and3_eq_toInt_emod4 k
                        let wksFin := [wxm, wxr, w2b, w3a, wr, wu, wrr, wu2,
                          wSX, wCX, w10', w11', w12']
                        sym => fsteps_nogrp; ftactic =>
                        refine wp_join0_ret (fun _ _ hq => hq) (fun Jq hJq => ?_)
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hq0 : (k.toInt % 4).toNat = 0 := by
                                rw [← hq4Mod, show k &&& 3#64 = 0#64 from hc]; rfl
                              obtain ⟨l0, o0, l1, o1, l2, o2, hm17⟩ := fb64Slot_copy
                                (by fperm hm16 :
                                  (Fb64Slot sPtr ⋆ Fb64WordAt (wPtr + 128#64) wSX ⋆ _) m16)
                              let m17 := storeMem (storeMem (storeMem m16 i64 sPtr wSX.mid_m)
                                i32 (sPtr + 8#64) wSX.rad_m) i32 (sPtr + 12#64) wSX.exp
                              obtain ⟨l3, o3, l4, o4, l5, o5, hm18⟩ := fb64Slot_copy
                                (by fperm hm17 :
                                  (Fb64Slot cPtr ⋆ Fb64WordAt (wPtr + 144#64) wCX ⋆ _) m17)
                              rw [m16_8]; refine ⟨_, l0, o0, ?_⟩; sym => fsteps_nogrp; ftactic =>
                              rw [m16_8]; refine ⟨_, l1, o1, ?_⟩; sym => fsteps_nogrp; ftactic =>
                              rw [m16_8]; refine ⟨_, l2, o2, ?_⟩; sym => fsteps_nogrp; ftactic =>
                              rw [m16_9]; refine ⟨_, l3, o3, ?_⟩; sym => fsteps_nogrp; ftactic =>
                              rw [m16_9]; refine ⟨_, l4, o4, ?_⟩; sym => fsteps_nogrp; ftactic =>
                              rw [m16_9]; refine ⟨_, l5, o5, ?_⟩
                              refine hJq _ (hQ wSX wCX wksFin _ hwfSX hwfCX rfl (fun xv hxv => ?_)
                                (by rw [fb64_arr13_unfold]; exact mem_cast_of hm18 (by fperm hm18)))
                              have hrot := cSin_cCos_add_int_half_pi
                                (xv - CReal.ofRat (k.toInt : Rat) *
                                  (CReal.ofRat (1 / 2) * cPi)) k.toInt
                              rw [hq0, show xv - CReal.ofRat (k.toInt : Rat) *
                                (CReal.ofRat (1 / 2) * cPi) +
                                CReal.ofRat (k.toInt : Rat) *
                                  (CReal.ofRat (1 / 2) * cPi) = xv by grind] at hrot
                              rw [hrot.1, hrot.2]; exact hWiden xv hxv
                          ftactic =>
                          refine wp_join0_ret (fun _ m' hq => hJq m' hq) (fun Jq1 hJq1 => ?_)
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hq1 : (k.toInt % 4).toNat = 1 := by
                                  rw [← hq4Mod, show k &&& 3#64 = 1#64 from hc]; rfl
                                obtain ⟨l0, o0, l1, o1, l2, o2, hm17⟩ := fb64Slot_copy
                                  (by fperm hm16 :
                                    (Fb64Slot sPtr ⋆ Fb64WordAt (wPtr + 144#64) wCX ⋆ _) m16)
                                rw [m16_9]; refine ⟨_, l0, o0, ?_⟩; sym => fsteps_nogrp; ftactic =>
                                rw [m16_9]; refine ⟨_, l1, o1, ?_⟩; sym => fsteps_nogrp; ftactic =>
                                rw [m16_9]; refine ⟨_, l2, o2, ?_⟩; sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_8]
                                refine hNeg _ _ _ _ ⟨wSX, _,
                                  fb64WordAt_reads (mem_cast_of hm17 (by fperm hm17)) hwfSX,
                                  mem_cast_of hm17 (by fperm hm17),
                                  fun wNegS m18 hwfNS hNSE hm18 => ?_⟩
                                refine hJq1 _ (hQ wCX wNegS wksFin m18 hwfCX hwfNS rfl
                                  (fun xv hxv => ?_) (by rw [fb64_arr13_unfold]; fperm hm18))
                                have hrot := cSin_cCos_add_int_half_pi
                                  (xv - CReal.ofRat (k.toInt : Rat) *
                                    (CReal.ofRat (1 / 2) * cPi)) k.toInt
                                rw [hq1, show xv - CReal.ofRat (k.toInt : Rat) *
                                  (CReal.ofRat (1 / 2) * cPi) +
                                  CReal.ofRat (k.toInt : Rat) *
                                    (CReal.ofRat (1 / 2) * cPi) = xv by grind] at hrot
                                rw [hrot.1, hrot.2]
                                exact ⟨(hWiden xv hxv).2, hNSE _ (hWiden xv hxv).1⟩
                            ftactic =>
                            refine wp_join0_ret (fun _ m' hq => hJq1 m' hq) (fun Jq2 hJq2 => ?_)
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hq2 : (k.toInt % 4).toNat = 2 := by
                                    rw [← hq4Mod, show k &&& 3#64 = 2#64 from hc]; rfl
                                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_8]
                                  refine hNeg _ _ _ _ ⟨wSX, _,
                                    fb64WordAt_reads (by fperm hm16) hwfSX,
                                    by fperm hm16, fun wNS m17 hwfNS hNSE hm17 => ?_⟩
                                  sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_9]
                                  refine hNeg _ _ _ _ ⟨wCX, _,
                                    fb64WordAt_reads (by fperm hm17) hwfCX,
                                    by fperm hm17, fun wNC m18 hwfNC hNCE hm18 => ?_⟩
                                  refine hJq2 _ (hQ wNS wNC wksFin m18 hwfNS hwfNC rfl
                                    (fun xv hxv => ?_) (by rw [fb64_arr13_unfold]; fperm hm18))
                                  have hrot := cSin_cCos_add_int_half_pi
                                    (xv - CReal.ofRat (k.toInt : Rat) *
                                      (CReal.ofRat (1 / 2) * cPi)) k.toInt
                                  rw [hq2, show xv - CReal.ofRat (k.toInt : Rat) *
                                    (CReal.ofRat (1 / 2) * cPi) +
                                    CReal.ofRat (k.toInt : Rat) *
                                      (CReal.ofRat (1 / 2) * cPi) = xv by grind] at hrot
                                  rw [hrot.1, hrot.2]
                                  exact ⟨hNSE _ (hWiden xv hxv).1, hNCE _ (hWiden xv hxv).2⟩
                              · ftactic =>
                                  have hq3 : (k.toInt % 4).toNat = 3 := by
                                    have hlt4 : (k &&& 3#64).toNat < 4 := by
                                      rw [BitVec.toNat_and,
                                        show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 by decide,
                                        Nat.and_two_pow_sub_one_eq_mod]
                                      exact Nat.mod_lt _ (by decide)
                                    have h0 : (k &&& 3#64) ≠ 0#64 := by assumption
                                    have h1 : (k &&& 3#64) ≠ 1#64 := by assumption
                                    have h2 : (k &&& 3#64) ≠ 2#64 := by assumption
                                    have hn0 : (k &&& 3#64).toNat ≠ 0 :=
                                      fun h => h0 (BitVec.eq_of_toNat_eq h)
                                    have hn1 : (k &&& 3#64).toNat ≠ 1 :=
                                      fun h => h1 (BitVec.eq_of_toNat_eq h)
                                    have hn2 : (k &&& 3#64).toNat ≠ 2 :=
                                      fun h => h2 (BitVec.eq_of_toNat_eq h)
                                    omega
                                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_9]
                                  refine hNeg _ _ _ _ ⟨wCX, _,
                                    fb64WordAt_reads (by fperm hm16) hwfCX,
                                    by fperm hm16, fun wNC m17 hwfNC hNCE hm17 => ?_⟩
                                  obtain ⟨l0, o0, l1, o1, l2, o2, hm18⟩ := fb64Slot_copy
                                    (by fperm hm17 :
                                      (Fb64Slot cPtr ⋆ Fb64WordAt (wPtr + 128#64) wSX ⋆ _) m17)
                                  sym => fsteps_nogrp; ftactic =>
                                  rw [m16_8]; refine ⟨_, l0, o0, ?_⟩
                                  sym => fsteps_nogrp; ftactic =>
                                  rw [m16_8]; refine ⟨_, l1, o1, ?_⟩
                                  sym => fsteps_nogrp; ftactic =>
                                  rw [m16_8]; refine ⟨_, l2, o2, ?_⟩
                                  refine hJq2 _ (hQ wNC wSX wksFin _ hwfNC hwfSX rfl
                                    (fun xv hxv => ?_)
                                    (by rw [fb64_arr13_unfold]
                                        exact mem_cast_of hm18 (by fperm hm18)))
                                  have hrot := cSin_cCos_add_int_half_pi
                                    (xv - CReal.ofRat (k.toInt : Rat) *
                                      (CReal.ofRat (1 / 2) * cPi)) k.toInt
                                  rw [hq3, show xv - CReal.ofRat (k.toInt : Rat) *
                                    (CReal.ofRat (1 / 2) * cPi) +
                                    CReal.ofRat (k.toInt : Rat) *
                                      (CReal.ofRat (1 / 2) * cPi) = xv by grind] at hrot
                                  rw [hrot.1, hrot.2]
                                  exact ⟨hNCE _ (hWiden xv hxv).2, (hWiden xv hxv).1⟩

/-- WP for `slvs2_ball_sin_cos` (fn 30): nullable wrapper around `slvs2_ball_sin_cos_core`. -/
theorem slvs2_ball_sin_cos_wp (Γ : Env)
    (hCore : Γ.Has "slvs2_ball_sin_cos_core" slvs2BallSinCosCoreSpec) :
    ∀ xs m Q X, slvs2BallSinCosSpec xs m Q X →
      Func.wp Γ slvs2_ball_sin_cos.body xs m Q X := by
  dsimp [slvs2_ball_sin_cos]
  rintro ⟨sPtr, cPtr, xPtr, wPtr, ⟨⟩⟩ m Q X ⟨wx, wks, R, hWfX, hLen, hMem, hQ⟩
  have h13 : 13 + 2 ≤ wks.length := by omega
  obtain ⟨hPreL, hMidL, hSufL, hSplit⟩ := slvs2Fb64ArrayAt_slice (k := 13) (len := 2) h13
    (by fperm hMem : (Slvs2Fb64ArrayAt wPtr wks ⋆ _) m)
  rcases hMidEq : (wks.drop 13).take 2 with _ | ⟨w13, _ | ⟨w14, _ | ⟨_, _⟩⟩⟩ <;>
    simp [hMidEq] at hMidL
  rw [hMidEq] at hSplit
  have hSufNil : wks.drop (13 + 2) = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hSufNil] at hSplit
  simp only [Slvs2Fb64ArrayAt] at hSplit
  have h208 : wPtr + BitVec.ofNat 64 (16 * 13) = wPtr + 208#64 := rfl
  have h224 : wPtr + 208#64 + 16#64 = wPtr + 224#64 := by rw [BitVec.add_assoc]; rfl
  rw [h208, h224] at hSplit
  unfold Func.wp slvs2_ball_sin_cos_body
  have hCorePre : (Fb64Slot (wPtr + 208#64) ⋆ Fb64Slot (wPtr + 224#64) ⋆ Fb64WordAt xPtr wx ⋆
      Slvs2Fb64ArrayAt wPtr (wks.take 13) ⋆
      ((if sPtr = 0#64 then emp else Fb64Slot sPtr) ⋆
       (if cPtr = 0#64 then emp else Fb64Slot cPtr) ⋆ R)) m := by
    have h1 : (Fb64Slot (wPtr + 208#64) ⋆ (Fb64WordAt (wPtr + 224#64) w14 ⋆ Fb64WordAt xPtr wx ⋆
        Slvs2Fb64ArrayAt wPtr (wks.take 13) ⋆
        (if sPtr = 0#64 then emp else Fb64Slot sPtr) ⋆
        (if cPtr = 0#64 then emp else Fb64Slot cPtr) ⋆ R)) m :=
      fb64WordAt_to_slot (by fperm hSplit)
    have h2 : (Fb64Slot (wPtr + 224#64) ⋆ (Fb64Slot (wPtr + 208#64) ⋆ Fb64WordAt xPtr wx ⋆
        Slvs2Fb64ArrayAt wPtr (wks.take 13) ⋆
        (if sPtr = 0#64 then emp else Fb64Slot sPtr) ⋆
        (if cPtr = 0#64 then emp else Fb64Slot cPtr) ⋆ R)) m :=
      fb64WordAt_to_slot (by fperm h1)
    fperm h2
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [m16_13, m16_14]
  refine hCore _ _ _ _ ⟨wx, wks.take 13, _, hWfX, hPreL, hCorePre,
    fun ws wc pre' m1 hwfS hwfC hPreL' hEnc hm1 => ?_⟩
  let wks' : List Fb64Word := pre' ++ [ws, wc]
  have hWks'L : wks'.length = 15 := by simp [wks', hPreL']
  have hArrRe : ∀ (P : Mem 64 → Prop) (mx : Mem 64),
      (Fb64WordAt (wPtr + 208#64) ws ⋆ Fb64WordAt (wPtr + 224#64) wc ⋆
        Slvs2Fb64ArrayAt wPtr pre' ⋆ P) mx →
      (Slvs2Fb64ArrayAt wPtr wks' ⋆ P) mx := fun P mx hmx => by
    dsimp only [wks']
    rw [slvs2Fb64ArrayAt_append, hPreL', h208]
    simp only [Slvs2Fb64ArrayAt]; rw [h224]; fperm hmx
  dsimp only
  refine wp_join_state0 (α := Unit)
    (Inv := fun _ m2 =>
      ((if sPtr = 0#64 then emp else Fb64WordAt sPtr ws) ⋆
       (if cPtr = 0#64 then emp else Fb64Slot cPtr) ⋆
       Fb64WordAt (wPtr + 208#64) ws ⋆ Fb64WordAt (wPtr + 224#64) wc ⋆
       Fb64WordAt xPtr wx ⋆ Slvs2Fb64ArrayAt wPtr pre' ⋆ R) m2)
    (fun _ _ m2 hm2 => ?_) (fun J1 hJ1 => ?_)
  · refine wp_join0_ret (fun _ _ hq => hq) (fun J2 hJ2 => ?_)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hcNe : cPtr ≠ 0#64 := hc
          rw [ite_eq_right hcNe] at hm2
          obtain ⟨l3, o3, l4, o4, l5, o5, hm3⟩ := fb64Slot_copy (by fperm hm2 :
            (Fb64Slot cPtr ⋆ Fb64WordAt (wPtr + 224#64) wc ⋆ _) m2)
          rw [m16_14]; refine ⟨_, l3, o3, ?_⟩; sym => fsteps_nogrp; ftactic =>
          rw [m16_14]; refine ⟨_, l4, o4, ?_⟩; sym => fsteps_nogrp; ftactic =>
          rw [m16_14]; refine ⟨_, l5, o5, ?_⟩
          refine hJ2 _ (hQ ws wc wks' _ hwfS hwfC hWks'L hEnc ?_)
          rw [ite_eq_right hcNe]
          have h3 := hArrRe _ _ (mem_cast_of hm3 (by fperm hm3 :
            (Fb64WordAt (wPtr + 208#64) ws ⋆ Fb64WordAt (wPtr + 224#64) wc ⋆
              Slvs2Fb64ArrayAt wPtr pre' ⋆
              ((if sPtr = 0#64 then emp else Fb64WordAt sPtr ws) ⋆
                Fb64WordAt cPtr wc ⋆ Fb64WordAt xPtr wx ⋆ R)) _))
          exact mem_cast_of h3 (by fperm h3)
      · ftactic =>
          have hcEq : cPtr = 0#64 := hc
          rw [ite_eq_left hcEq] at hm2
          refine hJ2 _ (hQ ws wc wks' _ hwfS hwfC hWks'L hEnc ?_)
          rw [ite_eq_left hcEq]
          have h3 := hArrRe _ _ (by fperm hm2 :
            (Fb64WordAt (wPtr + 208#64) ws ⋆ Fb64WordAt (wPtr + 224#64) wc ⋆
              Slvs2Fb64ArrayAt wPtr pre' ⋆
              ((if sPtr = 0#64 then emp else Fb64WordAt sPtr ws) ⋆
                Fb64WordAt xPtr wx ⋆ R)) m2)
          fperm h3
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hsNe : sPtr ≠ 0#64 := hc
          rw [ite_eq_right hsNe] at hm1
          obtain ⟨l0, o0, l1, o1, l2, o2, hm2⟩ := fb64Slot_copy (by fperm hm1 :
            (Fb64Slot sPtr ⋆ Fb64WordAt (wPtr + 208#64) ws ⋆ _) m1)
          rw [m16_13]; refine ⟨_, l0, o0, ?_⟩; sym => fsteps_nogrp; ftactic =>
          rw [m16_13]; refine ⟨_, l1, o1, ?_⟩; sym => fsteps_nogrp; ftactic =>
          rw [m16_13]; refine ⟨_, l2, o2, ?_⟩
          exact hJ1 () _ (by rw [ite_eq_right hsNe]; exact mem_cast_of hm2 (by fperm hm2))
      · ftactic =>
          have hsEq : sPtr = 0#64 := hc
          rw [ite_eq_left hsEq] at hm1
          exact hJ1 () m1 (by rw [ite_eq_left hsEq]; fperm hm1)

end

#assert_std3 slvs2_ball_sin_cos_reduce_wp
#assert_std3 slvs2_ball_sin_taylor_wp
#assert_std3 slvs2_ball_cos_taylor_wp
#assert_std3 slvs2_ball_sin_cos_core_wp
#assert_std3 slvs2_ball_sin_cos_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2SinCosWp
