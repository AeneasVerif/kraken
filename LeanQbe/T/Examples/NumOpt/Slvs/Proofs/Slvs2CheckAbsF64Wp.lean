/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallMath
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2CheckAbsF64Wp`: FrameCalc V2.8 WP for `slvs_ball_abs_hi_f64_bits`

Verifies outward-rounded (ceiling) pure-GPR IEEE-754 `binary64` encoding of the ball upper bound
`U = (|mid_m| + rad_m) * 2^exp` (`slvs_ball_abs_hi_f64_bits_wp`, `<= std3`, `0 sorry`, 100%
FrameCalc V2.8).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2AbsF64Wp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. BitVec & IEEE-754 Outward-Ceiling Helpers -/

private theorem abs_bv32_setWidth64_toNat (r : BitVec 32) : (r.setWidth 64).toNat = r.toNat := by
  have hr := r.isLt
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem abs_bv64_abs_toNat (x : BitVec 64) (_hx : x.toInt.natAbs < 2 ^ 63) :
    (if x.toInt < 0 then 0#64 - x else x).toNat = x.toInt.natAbs := by
  have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hxt := BitVec.toInt_eq_toNat_cond x
  have hlt := x.isLt
  by_cases hneg : x.toInt < 0
  · rw [ite_eq_left hneg, BitVec.zero_sub, BitVec.toNat_neg]
    have hpos : 0 < x.toNat := by split at hxt <;> omega
    rw [Nat.mod_eq_of_lt (by omega)]; split at hxt <;> omega
  · rw [ite_eq_right hneg]; split at hxt <;> omega

private theorem abs_bv64_clz_props {x : BitVec 64} (hne : x ≠ 0#64) :
    let k := 63 - x.clz.toNat
    x.clz.toNat ≤ 63 ∧ 2 ^ k ≤ x.toNat ∧ x.toNat < 2 ^ (k + 1) := by
  have hxpos : x.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hclz : x.clz.toNat = 64 - (x.toNat.log2 + 1) := by
    rw [BitVec.toNat_clz]; simp [hne]
  have hlg : x.toNat.log2 < 64 := (Nat.log2_lt hxpos).mpr x.isLt
  have hkEq : 63 - x.clz.toNat = x.toNat.log2 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [hkEq]; exact (Nat.le_log2 hxpos).mp (Nat.le_refl _)
  · rw [hkEq]; exact (Nat.log2_lt hxpos).mp (Nat.lt_succ_self _)

private theorem abs_bv64_pow2_sub1_mask {s : BitVec 64} (hs : s.toNat < 64) :
    ((1#64 <<< s) - 1#64).toNat = 2 ^ s.toNat - 1 := by
  have hpow : 2 ^ s.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
  have hpos : 0 < 2 ^ s.toNat := Nat.two_pow_pos s.toNat
  have hsh : (1#64 <<< s).toNat = 2 ^ s.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsh]; show 1 ≤ 2 ^ s.toNat; omega), hsh]; rfl

private theorem abs_bv64_and_mask_toNat (x : BitVec 64) {s : BitVec 64} (hs : s.toNat < 64) :
    (x &&& ((1#64 <<< s) - 1#64)).toNat = x.toNat % 2 ^ s.toNat := by
  rw [BitVec.toNat_and, abs_bv64_pow2_sub1_mask hs, Nat.and_two_pow_sub_one_eq_mod]

private theorem abs_bv64_ushr_toNat (x s : BitVec 64) :
    (x >>> s).toNat = x.toNat / 2 ^ s.toNat := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem f64_max_finite_bound {cap : BitVec 64}
    (hcapF : f64BitsIsFinite cap = true) (hcapS : cap >>> 63 = 0#64) :
    f64BitsToRat cap ≤ dyadicVal (Int.ofNat (2 ^ 53 - 1)) 971 ∧
    f64BitsToRat cap < dyadicVal 1 1024 := by
  have hmaxP := slvs_pack_normal_f64_rat (bexp := 2046) (sig := 2 ^ 53 - 1)
    (by decide) (by decide) (by decide) (by decide)
  have hle : cap ≤ BitVec.ofNat 64 (2046 * 2 ^ 52 + (2 ^ 53 - 1 - 2 ^ 52)) := by
    have hlt63 : cap.toNat < 2 ^ 63 := by
      have hsh := congrArg BitVec.toNat hcapS
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hsh
      change cap.toNat / 2 ^ 63 = 0 at hsh; have := cap.isLt; omega
    have hexp : f64ExpBits cap < 2047 := of_decide_eq_true hcapF
    unfold f64ExpBits at hexp
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod] at hexp
    have h252 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
    have h253 : (2 ^ 53 : Nat) = 9007199254740992 := by decide
    have h211 : (2 ^ 11 : Nat) = 2048 := by decide
    have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
    rw [BitVec.le_def, BitVec.toNat_ofNat]
    have hmod : (2046 * 2 ^ 52 + (2 ^ 53 - 1 - 2 ^ 52)) % 2 ^ 64 =
        2046 * 2 ^ 52 + (2 ^ 53 - 1 - 2 ^ 52) := Nat.mod_eq_of_lt (by decide)
    rw [hmod]; omega
  have h1 := (slvs_f64_nonneg_le_iff hcapF hcapS hmaxP.1 hmaxP.2.1).mp hle
  rw [hmaxP.2.2] at h1
  have h2 : dyadicVal (Int.ofNat (2 ^ 53 - 1)) 971 < dyadicVal 1 1024 := by
    have hsh := slvs_dyadicVal_shift_nat 1 53 971
    rw [show (971 : Int) + Int.ofNat 53 = 1024 by decide] at hsh
    rw [← hsh, dyadicVal_eq_zpow, dyadicVal_eq_zpow]
    exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by decide))
      (Rat.zpow_pos (by decide))
  exact ⟨h1, by grind⟩

private theorem slvs_bits_or_shift52 {bexp sig : Nat}
    (hbLo : 1 ≤ bexp) (hbHi : bexp ≤ 2046)
    (hsLo : 2 ^ 52 ≤ sig) (hsHi : sig < 2 ^ 53) :
    ((BitVec.ofNat 64 bexp <<< (52#64 : BitVec 64)) |||
      (BitVec.ofNat 64 sig &&& 0xFFFFFFFFFFFFF#64)) =
      BitVec.ofNat 64 (bexp * 2 ^ 52 + (sig - 2 ^ 52)) := by
  have h252 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h253 : (2 ^ 53 : Nat) = 9007199254740992 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
    BitVec.toNat_and,
    show (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 by decide,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 52 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (show bexp < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show sig < 2 ^ 64 by omega),
    Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show bexp * 2 ^ 52 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show bexp * 2 ^ 52 + (sig - 2 ^ 52) < 2 ^ 64 by omega),
    Nat.and_two_pow_sub_one_eq_mod, show sig % 2 ^ 52 = sig - 2 ^ 52 by omega]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 52
  · have h52 : 2 ^ 52 = 2 ^ (52 - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
    have hsplit : bexp * 2 ^ 52 = (bexp * 2 ^ (52 - i)) * 2 ^ i := by rw [h52, Nat.mul_assoc]
    have hev : 2 ∣ 2 ^ (52 - i) := by
      rw [show 52 - i = (51 - i) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    have hdiv2 : 2 ∣ bexp * 2 ^ (52 - i) := Nat.dvd_mul_left_of_dvd hev bexp
    obtain ⟨q, hq⟩ := hdiv2
    have h0 : (bexp * 2 ^ 52).testBit i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [hsplit, Nat.mul_div_cancel _ (Nat.two_pow_pos i), hq, Nat.and_comm 1,
        Nat.and_one_is_mod, Nat.mul_mod_right]; rfl
    rw [h0, Bool.false_or]
    have hadd : (bexp * 2 ^ 52 + (sig - 2 ^ 52)).testBit i = (sig - 2 ^ 52).testBit i := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), hq,
        Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
      have hm : ((sig - 2 ^ 52) / 2 ^ i + 2 * q) % 2 = ((sig - 2 ^ 52) / 2 ^ i) % 2 := by omega
      rw [hm]
    exact hadd.symm
  · have hlt : sig - 2 ^ 52 < 2 ^ i :=
      Nat.lt_of_lt_of_le (show sig - 2 ^ 52 < 2 ^ 52 by omega)
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hp : 2 ^ i = 2 ^ 52 * 2 ^ (i - 52) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (bexp * 2 ^ 52 + (sig - 2 ^ 52)) / 2 ^ i = (bexp * 2 ^ 52) / 2 ^ i := by
      rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 52),
        Nat.div_eq_of_lt (show sig - 2 ^ 52 < 2 ^ 52 by omega), Nat.zero_add,
        Nat.mul_div_cancel _ (Nat.two_pow_pos 52)]
    rw [hdiv]

private theorem slvs_abs_hi_zero_case {e : Int} :
    (f64BitsIsFinite 0#64 = true →
      (0#64 : BitVec 64) >>> 63 = 0#64 ∧ 0 ≤ f64BitsToRat 0#64 ∧
      dyadicVal (Int.ofNat 0) e ≤ f64BitsToRat 0#64) ∧
    (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
      dyadicVal (Int.ofNat 0) e ≤ f64BitsToRat cap →
      f64BitsIsFinite 0#64 = true ∧ f64BitsToRat 0#64 ≤ f64BitsToRat cap) := by
  have h0 : f64BitsToRat 0#64 = 0 := by
    unfold f64BitsToRat; simp [f64SignBit, f64ExpBits, f64FracBits, dyadicVal_zero]
  have hd0 : dyadicVal (Int.ofNat 0) e = 0 := dyadicVal_zero e
  refine ⟨fun _ => ⟨by decide, by rw [h0]; decide, by rw [h0, hd0]; decide⟩,
    fun _ _ _ hle => ⟨by decide, by rwa [h0, ← hd0]⟩⟩

private theorem slvs_abs_hi_ovf_case {u : Nat} {e : Int}
    (hge : dyadicVal 1 1024 ≤ dyadicVal (Int.ofNat u) e) :
    (f64BitsIsFinite 0x7FF0000000000000#64 = true →
      (0x7FF0000000000000#64 : BitVec 64) >>> 63 = 0#64 ∧
      0 ≤ f64BitsToRat 0x7FF0000000000000#64 ∧
      dyadicVal (Int.ofNat u) e ≤ f64BitsToRat 0x7FF0000000000000#64) ∧
    (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
      dyadicVal (Int.ofNat u) e ≤ f64BitsToRat cap →
      f64BitsIsFinite 0x7FF0000000000000#64 = true ∧
      f64BitsToRat 0x7FF0000000000000#64 ≤ f64BitsToRat cap) := by
  refine ⟨fun hf => absurd hf (by decide), fun _ hcapF hcapS hle => ?_⟩
  have hlt := (f64_max_finite_bound hcapF hcapS).2
  exfalso; grind

private theorem slvs_abs_hi_maxfin_ovf_case {u : Nat} {e : Int}
    (hgt : dyadicVal (Int.ofNat (2 ^ 53 - 1)) 971 < dyadicVal (Int.ofNat u) e) :
    (f64BitsIsFinite 0x7FF0000000000000#64 = true →
      (0x7FF0000000000000#64 : BitVec 64) >>> 63 = 0#64 ∧
      0 ≤ f64BitsToRat 0x7FF0000000000000#64 ∧
      dyadicVal (Int.ofNat u) e ≤ f64BitsToRat 0x7FF0000000000000#64) ∧
    (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
      dyadicVal (Int.ofNat u) e ≤ f64BitsToRat cap →
      f64BitsIsFinite 0x7FF0000000000000#64 = true ∧
      f64BitsToRat 0x7FF0000000000000#64 ≤ f64BitsToRat cap) := by
  refine ⟨fun hf => absurd hf (by decide), fun _ hcapF hcapS hle => ?_⟩
  have hmax := (f64_max_finite_bound hcapF hcapS).1
  exfalso; grind

private theorem slvs_abs_hi_tiny_case {u : Nat} {e : Int}
    (hpos : 0 < u) (hle : dyadicVal (Int.ofNat u) e ≤ dyadicVal 1 (-1074)) :
    (f64BitsIsFinite 1#64 = true →
      (1#64 : BitVec 64) >>> 63 = 0#64 ∧ 0 ≤ f64BitsToRat 1#64 ∧
      dyadicVal (Int.ofNat u) e ≤ f64BitsToRat 1#64) ∧
    (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
      dyadicVal (Int.ofNat u) e ≤ f64BitsToRat cap →
      f64BitsIsFinite 1#64 = true ∧ f64BitsToRat 1#64 ≤ f64BitsToRat cap) := by
  have h1P := slvs_pack_subnormal_f64_rat (sub := 1) (by decide)
  have h1Eq : BitVec.ofNat 64 1 = 1#64 := rfl
  rw [h1Eq] at h1P
  have hUpos : (0 : Rat) < dyadicVal (Int.ofNat u) e :=
    slvs_dyadicVal_pos (Int.natCast_pos.mpr hpos) e
  refine ⟨fun _ => ⟨h1P.2.1, by rw [h1P.2.2]; exact slvs_dyadicVal_nonneg (by decide) _,
    by rw [h1P.2.2]; exact hle⟩, fun cap hcapF hcapS hUle => ⟨h1P.1, ?_⟩⟩
  refine slvs_f64_ceil_le_of_le h1P.1 h1P.2.1 hcapF hcapS hUle fun _ => ?_
  have h0 : f64BitsToRat (1#64 - 1#64) = 0 := by
    change f64BitsToRat 0#64 = 0
    unfold f64BitsToRat; simp [f64SignBit, f64ExpBits, f64FracBits, dyadicVal_zero]
  rwa [h0]

private theorem slvs_abs_hi_exact_case {u : Nat} {e : Int} {res : BitVec 64}
    (hF : f64BitsIsFinite res = true) (hS : res >>> 63 = 0#64)
    (heq : f64BitsToRat res = dyadicVal (Int.ofNat u) e) :
    (f64BitsIsFinite res = true →
      res >>> 63 = 0#64 ∧ 0 ≤ f64BitsToRat res ∧
      dyadicVal (Int.ofNat u) e ≤ f64BitsToRat res) ∧
    (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
      dyadicVal (Int.ofNat u) e ≤ f64BitsToRat cap →
      f64BitsIsFinite res = true ∧ f64BitsToRat res ≤ f64BitsToRat cap) :=
  ⟨fun _ => ⟨hS, by rw [heq]; exact slvs_dyadicVal_nonneg (Int.natCast_nonneg _) _,
    by rw [heq]; exact Rat.le_refl⟩,
   fun _ _ _ hle => ⟨hF, by rwa [heq]⟩⟩

private theorem slvs_abs_hi_round_case {u : Nat} {e : Int} {res : BitVec 64}
    (hF : f64BitsIsFinite res = true) (hS : res >>> 63 = 0#64)
    (hUle : dyadicVal (Int.ofNat u) e ≤ f64BitsToRat res)
    (hPred : res ≠ 0#64 → f64BitsToRat (res - 1#64) < dyadicVal (Int.ofNat u) e) :
    (f64BitsIsFinite res = true →
      res >>> 63 = 0#64 ∧ 0 ≤ f64BitsToRat res ∧
      dyadicVal (Int.ofNat u) e ≤ f64BitsToRat res) ∧
    (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
      dyadicVal (Int.ofNat u) e ≤ f64BitsToRat cap →
      f64BitsIsFinite res = true ∧ f64BitsToRat res ≤ f64BitsToRat cap) :=
  ⟨fun _ => ⟨hS, Rat.le_trans (slvs_dyadicVal_nonneg (Int.natCast_nonneg _) _) hUle, hUle⟩,
   fun _ hcapF hcapS hcap => ⟨hF, slvs_f64_ceil_le_of_le hF hS hcapF hcapS hcap hPred⟩⟩

/-! ## 2. Pure Bit-Level Model Split by Regime (`normal` / `subnormal`) -/

private def slvsAbsHiNormal (u e kBV : BitVec 64) : BitVec 64 :=
  let e_top := e + kBV
  let (sig, e_top') :=
    if kBV ≤ 52#64 then (u <<< (52#64 - kBV), e_top)
    else
      let sh := kBV - 52#64
      let mask := (1#64 <<< sh) - 1#64
      let nz := if (u &&& mask) != 0#64 then 1#64 else 0#64
      let s0 := (u >>> sh) + nz
      if 0x0020000000000000#64 ≤ s0 then (0x0010000000000000#64, e_top + 1#64)
      else (s0, e_top)
  if (1023#64 : BitVec 64).slt e_top' then 0x7FF0000000000000#64
  else ((e_top' + 1023#64) <<< 52#64) ||| (sig &&& 0xFFFFFFFFFFFFF#64)

private def slvsAbsHiSubnorm (u e : BitVec 64) : BitVec 64 :=
  let s_sub := e + 1074#64
  let sub :=
    if !s_sub.slt 0#64 then u <<< s_sub
    else
      let rsh := 0#64 - s_sub
      let mask := (1#64 <<< rsh) - 1#64
      let nz := if (u &&& mask) != 0#64 then 1#64 else 0#64
      (u >>> rsh) + nz
  if 0x0010000000000000#64 ≤ sub then 0x0010000000000000#64 else sub

private def slvsAbsHiModel (u e : BitVec 64) : BitVec 64 :=
  if u == 0#64 then 0#64
  else
    let k := 63#64 - u.clz
    let e_top := e + k
    if (1023#64 : BitVec 64).slt e_top then 0x7FF0000000000000#64
    else if e_top.slt (BitVec.ofInt 64 (-1074)) then 1#64
    else if !e_top.slt (BitVec.ofInt 64 (-1022)) then slvsAbsHiNormal u e k
    else slvsAbsHiSubnorm u e

private theorem slvsAbsHiNormal_sound {u e kBV : BitVec 64}
    (hkLe60 : kBV.toNat ≤ 60)
    (hpowLo : 2 ^ kBV.toNat ≤ u.toNat) (hpowHi : u.toNat < 2 ^ (kBV.toNat + 1))
    (hetI : (e + kBV).toInt = e.toInt + Int.ofNat kBV.toNat)
    (hgeNorm : -1022 ≤ e.toInt + Int.ofNat kBV.toNat)
    (hle1023 : e.toInt + Int.ofNat kBV.toNat ≤ 1023) :
    let res := slvsAbsHiNormal u e kBV
    (f64BitsIsFinite res = true →
      res >>> 63 = 0#64 ∧ 0 ≤ f64BitsToRat res ∧
      dyadicVal (Int.ofNat u.toNat) e.toInt ≤ f64BitsToRat res) ∧
    (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
      dyadicVal (Int.ofNat u.toNat) e.toInt ≤ f64BitsToRat cap →
      f64BitsIsFinite res = true ∧ f64BitsToRat res ≤ f64BitsToRat cap) := by
  intro res; dsimp only [res, slvsAbsHiNormal]
  have h252 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h253 : (2 ^ 53 : Nat) = 9007199254740992 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h264I : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  have hovf : (1023#64 : BitVec 64).slt (e + kBV) = false := by
    apply Bool.eq_false_iff.mpr; intro h
    have hlt := BitVec.slt_iff_toInt_lt.mp h
    rw [hetI, show (1023#64 : BitVec 64).toInt = 1023 from rfl] at hlt
    simp only [Int.ofNat_eq_natCast] at hle1023 hlt; omega
  have hbexpB : 1 ≤ (e.toInt + Int.ofNat kBV.toNat + 1023).toNat ∧
      (e.toInt + Int.ofNat kBV.toNat + 1023).toNat ≤ 2046 := by
    simp only [Int.ofNat_eq_natCast] at hgeNorm hle1023 ⊢; omega
  by_cases hk52 : kBV ≤ 52#64
  · simp only [hk52, ↓reduceIte, hovf, Bool.false_eq_true]
    have hkLe52 : kBV.toNat ≤ 52 := BitVec.le_def.mp hk52
    have hshN : (52#64 - kBV).toNat = 52 - kBV.toNat := by
      rw [BitVec.toNat_sub_of_le hk52]; rfl
    have hsigHi0 : u.toNat * 2 ^ (52 - kBV.toNat) < 2 ^ 53 := by
      have h2 := Nat.mul_lt_mul_of_pos_right hpowHi (Nat.two_pow_pos (52 - kBV.toNat))
      rwa [← Nat.pow_add, show kBV.toNat + 1 + (52 - kBV.toNat) = 53 by omega] at h2
    have hsigN : (u <<< (52#64 - kBV)).toNat = u.toNat * 2 ^ (52 - kBV.toNat) := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hshN, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega)]
    have hsigLo : 2 ^ 52 ≤ (u <<< (52#64 - kBV)).toNat := by
      rw [hsigN]
      have h2 := Nat.mul_le_mul_right (2 ^ (52 - kBV.toNat)) hpowLo
      rwa [← Nat.pow_add, show kBV.toNat + (52 - kBV.toNat) = 52 by omega] at h2
    have hsigHi : (u <<< (52#64 - kBV)).toNat < 2 ^ 53 := by rw [hsigN]; exact hsigHi0
    let bexpN := (e.toInt + Int.ofNat kBV.toNat + 1023).toNat
    have hbexpEq : (e + kBV) + 1023#64 = BitVec.ofNat 64 bexpN := by
      apply BitVec.eq_of_toNat_eq
      have hI : ((e + kBV) + 1023#64).toInt = Int.ofNat bexpN := by
        rw [BitVec.toInt_add, hetI, show (1023#64 : BitVec 64).toInt = 1023 from rfl,
          Int.bmod_eq_of_le (by simp only [Int.ofNat_eq_natCast] at hgeNorm hle1023 ⊢; omega)
            (by simp only [Int.ofNat_eq_natCast] at hgeNorm hle1023 ⊢; omega)]
        dsimp only [bexpN]; simp only [Int.ofNat_eq_natCast] at hgeNorm ⊢; omega
      have hxt := BitVec.toInt_eq_toNat_cond ((e + kBV) + 1023#64)
      rw [hI] at hxt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      split at hxt <;> (simp only [Int.ofNat_eq_natCast] at hxt; omega)
    have hsigEq : u <<< (52#64 - kBV) = BitVec.ofNat 64 (u <<< (52#64 - kBV)).toNat :=
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u <<< (52#64 - kBV)).isLt])
    rw [hbexpEq, hsigEq, slvs_bits_or_shift52 hbexpB.1 hbexpB.2 hsigLo hsigHi]
    have hP := slvs_pack_normal_f64_rat hbexpB.1 hbexpB.2 hsigLo hsigHi
    refine slvs_abs_hi_exact_case hP.1 hP.2.1 ?_
    rw [hP.2.2, hsigN]
    have hsh := slvs_dyadicVal_shift_nat (Int.ofNat u.toNat) (52 - kBV.toNat)
      (Int.ofNat bexpN - 1075)
    have heEq : (Int.ofNat bexpN - 1075) + Int.ofNat (52 - kBV.toNat) = e.toInt := by
      dsimp only [bexpN]; simp only [Int.ofNat_eq_natCast] at hgeNorm ⊢; omega
    rw [heEq] at hsh; rw [← hsh]; congr 1
  · simp only [hk52, ↓reduceIte]
    have h52N : (52#64 : BitVec 64).toNat = 52 := rfl
    have hkGt52 : 52 < kBV.toNat := by rw [BitVec.le_def, h52N] at hk52; omega
    let shBV := kBV - 52#64
    have hshN : shBV.toNat = kBV.toNat - 52 := by
      dsimp only [shBV]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h52N]; omega), h52N]
    have hshB : 1 ≤ shBV.toNat ∧ shBV.toNat ≤ 8 := by omega
    have hremN : (u &&& ((1#64 <<< shBV) - 1#64)).toNat = u.toNat % 2 ^ shBV.toNat :=
      abs_bv64_and_mask_toNat u (by omega)
    have hdivN : (u >>> shBV).toNat = u.toNat / 2 ^ shBV.toNat := abs_bv64_ushr_toNat u shBV
    have hdivLo : 2 ^ 52 ≤ u.toNat / 2 ^ shBV.toNat := by
      have hp : 2 ^ kBV.toNat = 2 ^ 52 * 2 ^ shBV.toNat := by rw [← Nat.pow_add]; congr 1; omega
      have h1 := hpowLo; rw [hp] at h1
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr h1
    have hdivHi : u.toNat / 2 ^ shBV.toNat < 2 ^ 53 := by
      have hp : 2 ^ (kBV.toNat + 1) = 2 ^ shBV.toNat * 2 ^ 53 := by
        rw [← Nat.pow_add]; congr 1; omega
      have h1 := hpowHi; rw [hp] at h1; exact Nat.div_lt_of_lt_mul h1
    let nzBV : BitVec 64 := if ((u &&& ((1#64 <<< shBV) - 1#64)) != 0#64) then 1#64 else 0#64
    have hnzN : nzBV.toNat = if u.toNat % 2 ^ shBV.toNat ≠ 0 then 1 else 0 := by
      dsimp only [nzBV]
      by_cases hz : u.toNat % 2 ^ shBV.toNat = 0
      · have hb : ((u &&& ((1#64 <<< shBV) - 1#64)) != 0#64) = false := by
          rw [bne_eq_false_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [hremN, hz]; rfl)
        rw [hb, ite_eq_right (by decide), ite_eq_right (fun h => h hz)]; rfl
      · have hb : ((u &&& ((1#64 <<< shBV) - 1#64)) != 0#64) = true := by
          rw [bne_iff_ne]; intro heq
          exact hz (by have := congrArg BitVec.toNat heq; rw [hremN] at this; exact this)
        rw [hb, ite_eq_left rfl, ite_eq_left hz]; rfl
    have hs0N : ((u >>> shBV) + nzBV).toNat =
        u.toNat / 2 ^ shBV.toNat + (if u.toNat % 2 ^ shBV.toNat ≠ 0 then 1 else 0) := by
      rw [BitVec.toNat_add, hdivN, hnzN, Nat.mod_eq_of_lt (by split <;> omega)]
    by_cases hcar : 0x0020000000000000#64 ≤ (u >>> shBV) + nzBV
    · change (let s0 := (u >>> shBV) + nzBV
        let p := if 0x0020000000000000#64 ≤ s0 then (0x0010000000000000#64, e + kBV + 1#64)
                 else (s0, e + kBV)
        let r := if (1023#64 : BitVec 64).slt p.2 then 0x7FF0000000000000#64
                 else ((p.2 + 1023#64) <<< 52#64) ||| (p.1 &&& 0xFFFFFFFFFFFFF#64)
        (f64BitsIsFinite r = true → r >>> 63 = 0#64 ∧ 0 ≤ f64BitsToRat r ∧
          dyadicVal (Int.ofNat u.toNat) e.toInt ≤ f64BitsToRat r) ∧
        (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
          dyadicVal (Int.ofNat u.toNat) e.toInt ≤ f64BitsToRat cap →
          f64BitsIsFinite r = true ∧ f64BitsToRat r ≤ f64BitsToRat cap))
      dsimp only; rw [ite_eq_left hcar]; dsimp only
      have hcarEq : u.toNat / 2 ^ shBV.toNat = 2 ^ 53 - 1 ∧ u.toNat % 2 ^ shBV.toNat ≠ 0 := by
        have h1 : 2 ^ 53 ≤ ((u >>> shBV) + nzBV).toNat := BitVec.le_def.mp hcar
        rw [hs0N] at h1; split at h1 <;> omega
      have het1I : ((e + kBV) + 1#64).toInt = e.toInt + Int.ofNat kBV.toNat + 1 := by
        rw [BitVec.toInt_add, hetI, show (1#64 : BitVec 64).toInt = 1 from rfl,
          Int.bmod_eq_of_le (by simp only [Int.ofNat_eq_natCast] at hgeNorm hle1023 ⊢; omega)
            (by simp only [Int.ofNat_eq_natCast] at hgeNorm hle1023 ⊢; omega)]
      by_cases hovf2 : (1023#64 : BitVec 64).slt ((e + kBV) + 1#64) = true
      · rw [ite_eq_left hovf2]
        have hetEq : e.toInt + Int.ofNat kBV.toNat = 1023 := by
          have h := BitVec.slt_iff_toInt_lt.mp hovf2
          rw [het1I, show (1023#64 : BitVec 64).toInt = 1023 from rfl] at h
          simp only [Int.ofNat_eq_natCast] at hle1023 h ⊢; omega
        refine slvs_abs_hi_maxfin_ovf_case ?_
        have hsh := slvs_dyadicVal_shift_nat (Int.ofNat (2 ^ 53 - 1)) shBV.toNat e.toInt
        have he971 : e.toInt + Int.ofNat shBV.toNat = 971 := by
          simp only [Int.ofNat_eq_natCast] at hetEq ⊢; omega
        rw [he971] at hsh; rw [← hsh, dyadicVal_eq_zpow, dyadicVal_eq_zpow]
        refine Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr ?_)
          (Rat.zpow_pos (by decide))
        have hdm := Nat.div_add_mod u.toNat (2 ^ shBV.toNat)
        rw [hcarEq.1, Nat.mul_comm] at hdm; simp only [Int.ofNat_eq_natCast]; omega
      · rw [ite_eq_right hovf2]
        have hle1022 : e.toInt + Int.ofNat kBV.toNat ≤ 1022 := by
          have h : ¬((1023 : Int) < e.toInt + Int.ofNat kBV.toNat + 1) := fun hlt =>
            hovf2 (BitVec.slt_iff_toInt_lt.mpr (by
              rw [het1I, show (1023#64 : BitVec 64).toInt = 1023 from rfl]; exact hlt))
          simp only [Int.ofNat_eq_natCast] at h ⊢; omega
        let bexpN := (e.toInt + Int.ofNat kBV.toNat + 1024).toNat
        have hbexpB2 : 2 ≤ bexpN ∧ bexpN ≤ 2046 := by
          dsimp only [bexpN]; simp only [Int.ofNat_eq_natCast] at hgeNorm hle1022 ⊢; omega
        have hbexpEq : ((e + kBV) + 1#64) + 1023#64 = BitVec.ofNat 64 bexpN := by
          apply BitVec.eq_of_toNat_eq
          have hI : (((e + kBV) + 1#64) + 1023#64).toInt = Int.ofNat bexpN := by
            rw [BitVec.toInt_add, het1I, show (1023#64 : BitVec 64).toInt = 1023 from rfl,
              Int.bmod_eq_of_le (by simp only [Int.ofNat_eq_natCast] at hgeNorm hle1022 ⊢; omega)
                (by simp only [Int.ofNat_eq_natCast] at hgeNorm hle1022 ⊢; omega)]
            dsimp only [bexpN]; simp only [Int.ofNat_eq_natCast] at hgeNorm ⊢; omega
          have hxt := BitVec.toInt_eq_toNat_cond (((e + kBV) + 1#64) + 1023#64)
          rw [hI] at hxt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          split at hxt <;> (simp only [Int.ofNat_eq_natCast] at hxt; omega)
        rw [hbexpEq,
          show (0x0010000000000000#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 52) by decide,
          slvs_bits_or_shift52 (by omega) hbexpB2.2 (by decide) (by decide)]
        have hP := slvs_pack_normal_f64_rat (bexp := bexpN) (sig := 2 ^ 52)
          (by omega) hbexpB2.2 (by decide) (by decide)
        refine slvs_abs_hi_round_case hP.1 hP.2.1 ?_ ?_
        · rw [hP.2.2]
          have hsh := slvs_dyadicVal_shift_nat (Int.ofNat (2 ^ 52)) (shBV.toNat + 1) e.toInt
          have heEq : e.toInt + Int.ofNat (shBV.toNat + 1) = Int.ofNat bexpN - 1075 := by
            dsimp only [bexpN]; simp only [Int.ofNat_eq_natCast] at hgeNorm ⊢; omega
          rw [heEq] at hsh; rw [← hsh]
          refine slvs_dyadicVal_mono ?_ _
          have hp : 2 ^ 52 * 2 ^ (shBV.toNat + 1) = 2 ^ (kBV.toNat + 1) := by
            rw [← Nat.pow_add]; congr 1; omega
          simp only [Int.ofNat_eq_natCast]
          exact Int.ofNat_le.mpr (by rw [hp]; exact Nat.le_of_lt hpowHi)
        · intro _
          have hresN : (BitVec.ofNat 64 (bexpN * 2 ^ 52 + (2 ^ 52 - 2 ^ 52))).toNat =
              bexpN * 2 ^ 52 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          have hpred : BitVec.ofNat 64 (bexpN * 2 ^ 52 + (2 ^ 52 - 2 ^ 52)) - 1#64 =
              BitVec.ofNat 64 ((bexpN - 1) * 2 ^ 52 + (2 ^ 53 - 1 - 2 ^ 52)) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hresN]; change 1 ≤ _; omega), hresN,
              show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
            omega
          rw [hpred]
          have hPprev := slvs_pack_normal_f64_rat (bexp := bexpN - 1) (sig := 2 ^ 53 - 1)
            (by omega) (by omega) (by decide) (by decide)
          rw [hPprev.2.2]
          have hsh := slvs_dyadicVal_shift_nat (Int.ofNat (2 ^ 53 - 1)) shBV.toNat e.toInt
          have heEq : e.toInt + Int.ofNat shBV.toNat = Int.ofNat (bexpN - 1) - 1075 := by
            dsimp only [bexpN]; simp only [Int.ofNat_eq_natCast] at hgeNorm ⊢; omega
          rw [heEq] at hsh; rw [← hsh, dyadicVal_eq_zpow, dyadicVal_eq_zpow]
          refine Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr ?_)
            (Rat.zpow_pos (by decide))
          have hdm := Nat.div_add_mod u.toNat (2 ^ shBV.toNat)
          rw [hcarEq.1, Nat.mul_comm] at hdm; simp only [Int.ofNat_eq_natCast]; omega
    · change (let s0 := (u >>> shBV) + nzBV
        let p := if 0x0020000000000000#64 ≤ s0 then (0x0010000000000000#64, e + kBV + 1#64)
                 else (s0, e + kBV)
        let r := if (1023#64 : BitVec 64).slt p.2 then 0x7FF0000000000000#64
                 else ((p.2 + 1023#64) <<< 52#64) ||| (p.1 &&& 0xFFFFFFFFFFFFF#64)
        (f64BitsIsFinite r = true → r >>> 63 = 0#64 ∧ 0 ≤ f64BitsToRat r ∧
          dyadicVal (Int.ofNat u.toNat) e.toInt ≤ f64BitsToRat r) ∧
        (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
          dyadicVal (Int.ofNat u.toNat) e.toInt ≤ f64BitsToRat cap →
          f64BitsIsFinite r = true ∧ f64BitsToRat r ≤ f64BitsToRat cap))
      dsimp only; rw [ite_eq_right hcar]; dsimp only; rw [hovf, ite_eq_right (by decide)]
      let bexpN := (e.toInt + Int.ofNat kBV.toNat + 1023).toNat
      have hsigHi : ((u >>> shBV) + nzBV).toNat < 2 ^ 53 := by
        rw [BitVec.le_def] at hcar; change ¬(2 ^ 53 ≤ _) at hcar; omega
      have hsigLo : 2 ^ 52 ≤ ((u >>> shBV) + nzBV).toNat := by rw [hs0N]; split <;> omega
      have hbexpEq : (e + kBV) + 1023#64 = BitVec.ofNat 64 bexpN := by
        apply BitVec.eq_of_toNat_eq
        have hI : ((e + kBV) + 1023#64).toInt = Int.ofNat bexpN := by
          rw [BitVec.toInt_add, hetI, show (1023#64 : BitVec 64).toInt = 1023 from rfl,
            Int.bmod_eq_of_le (by simp only [Int.ofNat_eq_natCast] at hgeNorm hle1023 ⊢; omega)
              (by simp only [Int.ofNat_eq_natCast] at hgeNorm hle1023 ⊢; omega)]
          dsimp only [bexpN]; simp only [Int.ofNat_eq_natCast] at hgeNorm ⊢; omega
        have hxt := BitVec.toInt_eq_toNat_cond ((e + kBV) + 1023#64)
        rw [hI] at hxt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        split at hxt <;> (simp only [Int.ofNat_eq_natCast] at hxt; omega)
      have hsigEq : (u >>> shBV) + nzBV = BitVec.ofNat 64 ((u >>> shBV) + nzBV).toNat :=
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((u >>> shBV) + nzBV).isLt])
      rw [hbexpEq, hsigEq, slvs_bits_or_shift52 hbexpB.1 hbexpB.2 hsigLo hsigHi]
      have hP := slvs_pack_normal_f64_rat hbexpB.1 hbexpB.2 hsigLo hsigHi
      have hdm := Nat.div_add_mod u.toNat (2 ^ shBV.toNat)
      have heEq : e.toInt + Int.ofNat shBV.toNat = Int.ofNat bexpN - 1075 := by
        dsimp only [bexpN]; simp only [Int.ofNat_eq_natCast] at hgeNorm ⊢; omega
      by_cases hrem0 : u.toNat % 2 ^ shBV.toNat = 0
      · refine slvs_abs_hi_exact_case hP.1 hP.2.1 ?_
        rw [hP.2.2, hs0N, ite_eq_right (fun h => h hrem0), Nat.add_zero]
        have hsh := slvs_dyadicVal_shift_nat (Int.ofNat (u.toNat / 2 ^ shBV.toNat))
          shBV.toNat e.toInt
        rw [heEq] at hsh; rw [← hsh]; congr 1
        have hnat : (u.toNat / 2 ^ shBV.toNat) * 2 ^ shBV.toNat = u.toNat := by
          rw [Nat.mul_comm] at hdm; omega
        change Int.ofNat ((u.toNat / 2 ^ shBV.toNat) * 2 ^ shBV.toNat) = Int.ofNat u.toNat
        rw [hnat]
      · refine slvs_abs_hi_round_case hP.1 hP.2.1 ?_ ?_
        · rw [hP.2.2, hs0N, ite_eq_left hrem0]
          have hsh := slvs_dyadicVal_shift_nat (Int.ofNat (u.toNat / 2 ^ shBV.toNat + 1))
            shBV.toNat e.toInt
          rw [heEq] at hsh; rw [← hsh]
          refine slvs_dyadicVal_mono ?_ _
          have hmodLt := Nat.mod_lt u.toNat (Nat.two_pow_pos shBV.toNat)
          have hnat : u.toNat ≤ (u.toNat / 2 ^ shBV.toNat + 1) * 2 ^ shBV.toNat := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (u.toNat / 2 ^ shBV.toNat)]; omega
          simp only [Int.ofNat_eq_natCast]; exact Int.ofNat_le.mpr hnat
        · intro _
          have hresN : (BitVec.ofNat 64 (bexpN * 2 ^ 52 +
              (((u >>> shBV) + nzBV).toNat - 2 ^ 52))).toNat =
              bexpN * 2 ^ 52 + (((u >>> shBV) + nzBV).toNat - 2 ^ 52) := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hpred : BitVec.ofNat 64 (bexpN * 2 ^ 52 +
              (((u >>> shBV) + nzBV).toNat - 2 ^ 52)) - 1#64 =
              BitVec.ofNat 64 (bexpN * 2 ^ 52 + ((u.toNat / 2 ^ shBV.toNat) - 2 ^ 52)) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hresN]; change 1 ≤ _; omega), hresN,
              show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), hs0N, ite_eq_left hrem0]
            omega
          rw [hpred]
          have hPprev := slvs_pack_normal_f64_rat hbexpB.1 hbexpB.2 hdivLo hdivHi
          rw [hPprev.2.2]
          have hsh := slvs_dyadicVal_shift_nat (Int.ofNat (u.toNat / 2 ^ shBV.toNat))
            shBV.toNat e.toInt
          rw [heEq] at hsh; rw [← hsh, dyadicVal_eq_zpow, dyadicVal_eq_zpow]
          refine Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr ?_)
            (Rat.zpow_pos (by decide))
          rw [Nat.mul_comm] at hdm; simp only [Int.ofNat_eq_natCast]; omega

private theorem slvsAbsHiSubnorm_sound {u e : BitVec 64} {k : Nat}
    (hkLe60 : k ≤ 60) (hpowHi : u.toNat < 2 ^ (k + 1))
    (heB : e.toInt.natAbs ≤ 2 ^ 29)
    (hgeTiny : -1074 ≤ e.toInt + Int.ofNat k) (hltNorm : e.toInt + Int.ofNat k < -1022) :
    let res := slvsAbsHiSubnorm u e
    (f64BitsIsFinite res = true →
      res >>> 63 = 0#64 ∧ 0 ≤ f64BitsToRat res ∧
      dyadicVal (Int.ofNat u.toNat) e.toInt ≤ f64BitsToRat res) ∧
    (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
      dyadicVal (Int.ofNat u.toNat) e.toInt ≤ f64BitsToRat cap →
      f64BitsIsFinite res = true ∧ f64BitsToRat res ≤ f64BitsToRat cap) := by
  intro res; dsimp only [res, slvsAbsHiSubnorm]
  have h252 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h264I : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  have hsSubI : (e + 1074#64).toInt = e.toInt + 1074 := by
    rw [BitVec.toInt_add, show (1074#64 : BitVec 64).toInt = 1074 from rfl,
      Int.bmod_eq_of_le (by omega) (by omega)]
  by_cases hsNN : (!(e + 1074#64).slt 0#64) = true
  · rw [ite_eq_left hsNN]
    have hsGe0 : 0 ≤ e.toInt + 1074 := by
      have hnf : (e + 1074#64).slt 0#64 = false := by
        rw [Bool.not_eq_true'] at hsNN; exact hsNN
      have h : ¬(e.toInt + 1074 < 0) := fun hlt =>
        Bool.false_ne_true (hnf.symm.trans (BitVec.slt_iff_toInt_lt.mpr (by
          rw [hsSubI, show (0#64 : BitVec 64).toInt = 0 from rfl]; exact hlt)))
      omega
    have hsLe51 : (e.toInt + 1074).toNat + k ≤ 51 := by
      simp only [Int.ofNat_eq_natCast] at hltNorm ⊢; omega
    have hsN : (e + 1074#64).toNat = (e.toInt + 1074).toNat := by
      have hxt := BitVec.toInt_eq_toNat_cond (e + 1074#64)
      have hlt := (e + 1074#64).isLt
      rw [hsSubI] at hxt; split at hxt <;> omega
    have hsubLt : u.toNat * 2 ^ (e + 1074#64).toNat < 2 ^ 52 := by
      have h2 := Nat.mul_lt_mul_of_pos_right hpowHi (Nat.two_pow_pos (e + 1074#64).toNat)
      rw [← Nat.pow_add] at h2
      exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by rw [hsN]; omega))
    have hsubN : (u <<< (e + 1074#64)).toNat = u.toNat * 2 ^ (e + 1074#64).toNat := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega)]
    have hnoCar : ¬(0x0010000000000000#64 ≤ u <<< (e + 1074#64)) := by
      rw [BitVec.le_def, hsubN]; change ¬(2 ^ 52 ≤ _); omega
    rw [ite_eq_right hnoCar]
    have hEqB : u <<< (e + 1074#64) = BitVec.ofNat 64 (u <<< (e + 1074#64)).toNat :=
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u <<< (e + 1074#64)).isLt])
    rw [hEqB]
    have hP := slvs_pack_subnormal_f64_rat (sub := (u <<< (e + 1074#64)).toNat)
      (by rw [hsubN]; exact hsubLt)
    refine slvs_abs_hi_exact_case hP.1 hP.2.1 ?_
    rw [hP.2.2, hsubN]
    have hsh := slvs_dyadicVal_shift_nat (Int.ofNat u.toNat) (e + 1074#64).toNat (-1074)
    have heEq : (-1074 : Int) + Int.ofNat (e + 1074#64).toNat = e.toInt := by
      rw [hsN]; simp only [Int.ofNat_eq_natCast]; omega
    rw [heEq] at hsh; rw [← hsh]; congr 1
  · rw [ite_eq_right hsNN]
    have hsLt0 : e.toInt + 1074 < 0 := by
      have hst : (e + 1074#64).slt 0#64 = true := by
        cases hb : (e + 1074#64).slt 0#64
        · rw [hb] at hsNN; exact absurd rfl hsNN
        · rfl
      have h := BitVec.slt_iff_toInt_lt.mp hst
      rw [hsSubI, show (0#64 : BitVec 64).toInt = 0 from rfl] at h; exact h
    let rshBV := 0#64 - (e + 1074#64)
    have hrshN : rshBV.toNat = (-(e.toInt + 1074)).toNat := by
      have h := abs_bv64_abs_toNat (e + 1074#64) (by rw [hsSubI]; omega)
      rw [ite_eq_left (by rw [hsSubI]; exact hsLt0)] at h
      dsimp only [rshBV]; rw [h, hsSubI]; omega
    have hrshB : 1 ≤ rshBV.toNat ∧ rshBV.toNat ≤ k ∧ k - rshBV.toNat ≤ 51 := by
      rw [hrshN]; simp only [Int.ofNat_eq_natCast] at hgeTiny hltNorm ⊢; omega
    have hremN : (u &&& ((1#64 <<< rshBV) - 1#64)).toNat = u.toNat % 2 ^ rshBV.toNat :=
      abs_bv64_and_mask_toNat u (by omega)
    have hdivN : (u >>> rshBV).toNat = u.toNat / 2 ^ rshBV.toNat := abs_bv64_ushr_toNat u rshBV
    have hdivLt : u.toNat / 2 ^ rshBV.toNat < 2 ^ 52 := by
      have h2 : u.toNat < 2 ^ rshBV.toNat * 2 ^ 52 := by
        rw [← Nat.pow_add]
        exact Nat.lt_of_lt_of_le hpowHi (Nat.pow_le_pow_right (by decide) (by omega))
      exact Nat.div_lt_of_lt_mul h2
    let nzBV : BitVec 64 := if ((u &&& ((1#64 <<< rshBV) - 1#64)) != 0#64) then 1#64 else 0#64
    have hnzN : nzBV.toNat = if u.toNat % 2 ^ rshBV.toNat ≠ 0 then 1 else 0 := by
      dsimp only [nzBV]
      by_cases hz : u.toNat % 2 ^ rshBV.toNat = 0
      · have hb : ((u &&& ((1#64 <<< rshBV) - 1#64)) != 0#64) = false := by
          rw [bne_eq_false_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [hremN, hz]; rfl)
        rw [hb, ite_eq_right (by decide), ite_eq_right (fun h => h hz)]; rfl
      · have hb : ((u &&& ((1#64 <<< rshBV) - 1#64)) != 0#64) = true := by
          rw [bne_iff_ne]; intro heq
          exact hz (by have := congrArg BitVec.toNat heq; rw [hremN] at this; exact this)
        rw [hb, ite_eq_left rfl, ite_eq_left hz]; rfl
    have hsubN : ((u >>> rshBV) + nzBV).toNat =
        u.toNat / 2 ^ rshBV.toNat + (if u.toNat % 2 ^ rshBV.toNat ≠ 0 then 1 else 0) := by
      rw [BitVec.toNat_add, hdivN, hnzN, Nat.mod_eq_of_lt (by split <;> omega)]
    have hdm := Nat.div_add_mod u.toNat (2 ^ rshBV.toNat)
    have heEq : e.toInt + Int.ofNat rshBV.toNat = -1074 := by
      rw [hrshN]; simp only [Int.ofNat_eq_natCast]; omega
    by_cases hcar : 0x0010000000000000#64 ≤ (u >>> rshBV) + nzBV
    · rw [ite_eq_left hcar]
      have hcarEq : u.toNat / 2 ^ rshBV.toNat = 2 ^ 52 - 1 ∧ u.toNat % 2 ^ rshBV.toNat ≠ 0 := by
        have h1 : 2 ^ 52 ≤ ((u >>> rshBV) + nzBV).toNat := BitVec.le_def.mp hcar
        rw [hsubN] at h1; split at h1 <;> omega
      have hP := slvs_pack_normal_f64_rat (bexp := 1) (sig := 2 ^ 52)
        (by decide) (by decide) (by decide) (by decide)
      have hEqN : BitVec.ofNat 64 (1 * 2 ^ 52 + (2 ^ 52 - 2 ^ 52)) =
          0x0010000000000000#64 := by decide
      rw [hEqN] at hP
      refine slvs_abs_hi_round_case hP.1 hP.2.1 ?_ ?_
      · rw [hP.2.2]
        have hsh := slvs_dyadicVal_shift_nat (Int.ofNat (2 ^ 52)) rshBV.toNat e.toInt
        rw [heEq] at hsh
        change dyadicVal (Int.ofNat u.toNat) e.toInt ≤ dyadicVal (Int.ofNat (2 ^ 52)) (-1074)
        rw [← hsh]
        refine slvs_dyadicVal_mono ?_ _
        have hmodLt := Nat.mod_lt u.toNat (Nat.two_pow_pos rshBV.toNat)
        rw [hcarEq.1, Nat.mul_comm] at hdm
        have : (2 ^ 52 - 1) * 2 ^ rshBV.toNat + 2 ^ rshBV.toNat = 2 ^ 52 * 2 ^ rshBV.toNat := by
          rw [Nat.sub_mul, Nat.one_mul]; omega
        simp only [Int.ofNat_eq_natCast]; omega
      · intro _
        have hpred : (0x0010000000000000#64 : BitVec 64) - 1#64 = BitVec.ofNat 64 (2 ^ 52 - 1) := by
          decide
        rw [hpred]
        have hPprev := slvs_pack_subnormal_f64_rat (sub := 2 ^ 52 - 1) (by decide)
        rw [hPprev.2.2]
        have hsh := slvs_dyadicVal_shift_nat (Int.ofNat (2 ^ 52 - 1)) rshBV.toNat e.toInt
        rw [heEq] at hsh; rw [← hsh, dyadicVal_eq_zpow, dyadicVal_eq_zpow]
        refine Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr ?_)
          (Rat.zpow_pos (by decide))
        rw [hcarEq.1, Nat.mul_comm] at hdm; simp only [Int.ofNat_eq_natCast]; omega
    · rw [ite_eq_right hcar]
      let subVal : Nat := ((u >>> rshBV) + nzBV).toNat
      have hsubLt : subVal < 2 ^ 52 := by
        rw [BitVec.le_def] at hcar; change ¬(2 ^ 52 ≤ subVal) at hcar; omega
      have hEqB : (u >>> rshBV) + nzBV = BitVec.ofNat 64 subVal :=
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((u >>> rshBV) + nzBV).isLt])
      rw [hEqB]
      have hP := slvs_pack_subnormal_f64_rat hsubLt
      by_cases hrem0 : u.toNat % 2 ^ rshBV.toNat = 0
      · refine slvs_abs_hi_exact_case hP.1 hP.2.1 ?_
        rw [hP.2.2]
        have hsv : subVal = u.toNat / 2 ^ rshBV.toNat := by
          dsimp only [subVal]; rw [hsubN, ite_eq_right (fun h => h hrem0), Nat.add_zero]
        rw [hsv]
        have hsh := slvs_dyadicVal_shift_nat (Int.ofNat (u.toNat / 2 ^ rshBV.toNat))
          rshBV.toNat e.toInt
        rw [heEq] at hsh; rw [← hsh]
        apply congrArg (fun m => dyadicVal m e.toInt)
        have hnat : (u.toNat / 2 ^ rshBV.toNat) * 2 ^ rshBV.toNat = u.toNat := by
          rw [Nat.mul_comm] at hdm; omega
        change Int.ofNat ((u.toNat / 2 ^ rshBV.toNat) * 2 ^ rshBV.toNat) = Int.ofNat u.toNat
        rw [hnat]
      · refine slvs_abs_hi_round_case hP.1 hP.2.1 ?_ ?_
        · rw [hP.2.2]
          have hsv : subVal = u.toNat / 2 ^ rshBV.toNat + 1 := by
            dsimp only [subVal]; rw [hsubN, ite_eq_left hrem0]
          rw [hsv]
          have hsh := slvs_dyadicVal_shift_nat (Int.ofNat (u.toNat / 2 ^ rshBV.toNat + 1))
            rshBV.toNat e.toInt
          rw [heEq] at hsh; rw [← hsh]
          refine slvs_dyadicVal_mono ?_ _
          have hmodLt := Nat.mod_lt u.toNat (Nat.two_pow_pos rshBV.toNat)
          have hnat : u.toNat ≤ (u.toNat / 2 ^ rshBV.toNat + 1) * 2 ^ rshBV.toNat := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (u.toNat / 2 ^ rshBV.toNat)]; omega
          simp only [Int.ofNat_eq_natCast]; exact Int.ofNat_le.mpr hnat
        · intro _
          have hresN : (BitVec.ofNat 64 subVal).toNat = subVal := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hsv : subVal = u.toNat / 2 ^ rshBV.toNat + 1 := by
            dsimp only [subVal]; rw [hsubN, ite_eq_left hrem0]
          have hpred : BitVec.ofNat 64 subVal - 1#64 =
              BitVec.ofNat 64 (u.toNat / 2 ^ rshBV.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hresN, hsv]; change 1 ≤ _; omega),
              hresN, hsv, show (1#64 : BitVec 64).toNat = 1 from rfl,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [hpred]
          have hPprev := slvs_pack_subnormal_f64_rat hdivLt
          rw [hPprev.2.2]
          have hsh := slvs_dyadicVal_shift_nat (Int.ofNat (u.toNat / 2 ^ rshBV.toNat))
            rshBV.toNat e.toInt
          rw [heEq] at hsh; rw [← hsh, dyadicVal_eq_zpow, dyadicVal_eq_zpow]
          refine Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr ?_)
            (Rat.zpow_pos (by decide))
          rw [Nat.mul_comm] at hdm; simp only [Int.ofNat_eq_natCast]; omega

private theorem slvsAbsHiModel_sound {u e : BitVec 64}
    (huLt : u.toNat < 2 ^ 61) (heB : e.toInt.natAbs ≤ 2 ^ 29) :
    let res := slvsAbsHiModel u e
    (f64BitsIsFinite res = true →
      res >>> 63 = 0#64 ∧ 0 ≤ f64BitsToRat res ∧
      dyadicVal (Int.ofNat u.toNat) e.toInt ≤ f64BitsToRat res) ∧
    (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
      dyadicVal (Int.ofNat u.toNat) e.toInt ≤ f64BitsToRat cap →
      f64BitsIsFinite res = true ∧ f64BitsToRat res ≤ f64BitsToRat cap) := by
  intro res; dsimp only [res, slvsAbsHiModel]
  have h261 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h264I : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  by_cases hu0 : (u == 0#64) = true
  · rw [ite_eq_left hu0]
    have huN : u.toNat = 0 := by rw [eq_of_beq hu0]; rfl
    rw [huN]; exact slvs_abs_hi_zero_case
  · rw [ite_eq_right hu0]
    have huNe : u ≠ 0#64 := fun h => hu0 (beq_iff_eq.mpr h)
    have huPos : 0 < u.toNat := by
      have : u.toNat ≠ 0 := fun h => huNe (BitVec.eq_of_toNat_eq h); omega
    obtain ⟨hclzLe, hpowLo, hpowHi⟩ := abs_bv64_clz_props huNe
    let kBV := 63#64 - u.clz
    have hkN : kBV.toNat = 63 - u.clz.toNat := by
      dsimp only [kBV]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change _ ≤ 63; omega)]; rfl
    have hkLe60 : kBV.toNat ≤ 60 := Classical.byContradiction fun hgt => by
      have hge61 : 61 ≤ 63 - u.clz.toNat := by omega
      have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge61; omega
    have hkI : kBV.toInt = Int.ofNat kBV.toNat := by
      have h := BitVec.toInt_eq_toNat_cond kBV
      simp only [show 2 * kBV.toNat < 2 ^ 64 by omega, ↓reduceIte] at h
      simpa [Int.ofNat_eq_natCast] using h
    have hetI : (e + kBV).toInt = e.toInt + Int.ofNat kBV.toNat := by
      rw [BitVec.toInt_add, hkI]; simp only [Int.ofNat_eq_natCast]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    by_cases hovf : (1023#64 : BitVec 64).slt (e + kBV) = true
    · rw [ite_eq_left hovf]
      have hgt1023 : 1023 < e.toInt + Int.ofNat kBV.toNat := by
        have h := BitVec.slt_iff_toInt_lt.mp hovf; rwa [hetI] at h
      refine slvs_abs_hi_ovf_case ?_
      have h1 : dyadicVal (Int.ofNat (2 ^ kBV.toNat)) e.toInt ≤
          dyadicVal (Int.ofNat u.toNat) e.toInt :=
        slvs_dyadicVal_mono (by
          simp only [Int.ofNat_eq_natCast]; exact Int.ofNat_le.mpr (by rw [hkN]; exact hpowLo)) _
      have h2 := slvs_dyadicVal_shift_nat 1 kBV.toNat e.toInt
      rw [Int.one_mul] at h2; rw [h2] at h1
      have h3 : dyadicVal 1 1024 ≤ dyadicVal 1 (e.toInt + Int.ofNat kBV.toNat) := by
        rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_one, Rat.one_mul, Rat.one_mul]
        have hdiff : e.toInt + Int.ofNat kBV.toNat =
            1024 + ((e.toInt + Int.ofNat kBV.toNat - 1024).toNat : Int) := by
          simp only [Int.ofNat_eq_natCast] at hgt1023 ⊢; omega
        rw [hdiff, Rat.zpow_add (by decide), Rat.zpow_natCast]
        have hge1 : (1 : Rat) ≤ (2 : Rat) ^ (e.toInt + Int.ofNat kBV.toNat - 1024).toNat := by
          have : 1 ≤ 2 ^ (e.toInt + Int.ofNat kBV.toNat - 1024).toNat := Nat.one_le_two_pow
          simpa [Rat.natCast_pow] using Rat.natCast_le_natCast.mpr this
        have := Rat.mul_le_mul_of_nonneg_left hge1
          (Rat.le_of_lt (Rat.zpow_pos (a := (2 : Rat)) (by decide) (n := 1024)))
        rwa [Rat.mul_one] at this
      exact Rat.le_trans h3 h1
    · rw [ite_eq_right hovf]
      have hle1023 : e.toInt + Int.ofNat kBV.toNat ≤ 1023 := by
        have h : ¬((1023 : Int) < e.toInt + Int.ofNat kBV.toNat) := fun hlt =>
          hovf (BitVec.slt_iff_toInt_lt.mpr (by
            rw [hetI, show (1023#64 : BitVec 64).toInt = 1023 from rfl]; exact hlt))
        simp only [Int.ofNat_eq_natCast] at h ⊢; omega
      by_cases htiny : (e + kBV).slt (BitVec.ofInt 64 (-1074)) = true
      · rw [ite_eq_left htiny]
        have hltTiny : e.toInt + Int.ofNat kBV.toNat < -1074 := by
          have h := BitVec.slt_iff_toInt_lt.mp htiny
          rw [hetI, show (BitVec.ofInt 64 (-1074)).toInt = -1074 by decide] at h; exact h
        refine slvs_abs_hi_tiny_case huPos ?_
        have h1 : dyadicVal (Int.ofNat u.toNat) e.toInt ≤
            dyadicVal (Int.ofNat (2 ^ (kBV.toNat + 1))) e.toInt :=
          slvs_dyadicVal_mono (by
            simp only [Int.ofNat_eq_natCast]
            exact Int.ofNat_le.mpr (by rw [hkN]; exact Nat.le_of_lt hpowHi)) _
        have h2 := slvs_dyadicVal_shift_nat 1 (kBV.toNat + 1) e.toInt
        rw [Int.one_mul] at h2; rw [h2] at h1
        have h3 : dyadicVal 1 (e.toInt + Int.ofNat (kBV.toNat + 1)) ≤ dyadicVal 1 (-1074) := by
          rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_one, Rat.one_mul, Rat.one_mul]
          let d := (-1074 - (e.toInt + Int.ofNat (kBV.toNat + 1))).toNat
          have hdiff : (-1074 : Int) = (e.toInt + Int.ofNat (kBV.toNat + 1)) + (d : Int) := by
            dsimp only [d]; simp only [Int.ofNat_eq_natCast] at hltTiny ⊢; omega
          conv => rhs; rw [hdiff, Rat.zpow_add (by decide), Rat.zpow_natCast]
          have hge1 : (1 : Rat) ≤ (2 : Rat) ^ d := by
            have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
            simpa [Rat.natCast_pow] using Rat.natCast_le_natCast.mpr this
          have := Rat.mul_le_mul_of_nonneg_left hge1
            (Rat.le_of_lt (Rat.zpow_pos (a := (2 : Rat)) (by decide)
              (n := e.toInt + Int.ofNat (kBV.toNat + 1))))
          rwa [Rat.mul_one] at this
        exact Rat.le_trans h1 h3
      · rw [ite_eq_right htiny]
        have hgeTiny : -1074 ≤ e.toInt + Int.ofNat kBV.toNat := by
          have h : ¬(e.toInt + Int.ofNat kBV.toNat < -1074) := fun hlt =>
            htiny (BitVec.slt_iff_toInt_lt.mpr (by
              rw [hetI, show (BitVec.ofInt 64 (-1074)).toInt = -1074 by decide]; exact hlt))
          simp only [Int.ofNat_eq_natCast] at h ⊢; omega
        by_cases hnorm : (!(e + kBV).slt (BitVec.ofInt 64 (-1022))) = true
        · rw [ite_eq_left hnorm]
          have hgeNorm : -1022 ≤ e.toInt + Int.ofNat kBV.toNat := by
            have hnf : (e + kBV).slt (BitVec.ofInt 64 (-1022)) = false := by
              rw [Bool.not_eq_true'] at hnorm; exact hnorm
            have h : ¬(e.toInt + Int.ofNat kBV.toNat < -1022) := fun hlt =>
              Bool.false_ne_true (hnf.symm.trans (BitVec.slt_iff_toInt_lt.mpr (by
                rw [hetI, show (BitVec.ofInt 64 (-1022)).toInt = -1022 by decide]; exact hlt)))
            simp only [Int.ofNat_eq_natCast] at h ⊢; omega
          exact slvsAbsHiNormal_sound hkLe60 (by rw [hkN]; exact hpowLo)
            (by rw [hkN]; exact hpowHi) hetI hgeNorm hle1023
        · rw [ite_eq_right hnorm]
          have hltNorm : e.toInt + Int.ofNat kBV.toNat < -1022 := by
            have hst : (e + kBV).slt (BitVec.ofInt 64 (-1022)) = true := by
              cases hb : (e + kBV).slt (BitVec.ofInt 64 (-1022))
              · rw [hb] at hnorm; exact absurd rfl hnorm
              · rfl
            have h := BitVec.slt_iff_toInt_lt.mp hst
            rw [hetI, show (BitVec.ofInt 64 (-1022)).toInt = -1022 by decide] at h; exact h
          exact slvsAbsHiSubnorm_sound hkLe60 (by rw [hkN]; exact hpowHi) heB hgeTiny hltNorm

private def AbsHiPost (u : Nat) (e : Int) (bits : BitVec 64) : Prop :=
  (f64BitsIsFinite bits = true →
    bits >>> 63 = 0#64 ∧ 0 ≤ f64BitsToRat bits ∧
    dyadicVal (Int.ofNat u) e ≤ f64BitsToRat bits) ∧
  (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
    dyadicVal (Int.ofNat u) e ≤ f64BitsToRat cap →
    f64BitsIsFinite bits = true ∧ f64BitsToRat bits ≤ f64BitsToRat cap)

private theorem nat_mod_2p64_mod_64 (n : Nat) : (n % 18446744073709551616) % 64 = n % 64 :=
  Nat.mod_mod_of_dvd n (by decide)

private theorem nat_ushr_mod_2p64 (a b : Nat) :
    ((a % 18446744073709551616) >>> b) % 18446744073709551616 =
      (a % 18446744073709551616) >>> b := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide)))

private theorem bv64_sle_eq_not_slt (a b : BitVec 64) : a.sle b = !b.slt a := by
  cases h : a.sle b
  · have hlt : b.toInt < a.toInt := by
      have hn : ¬(a.toInt ≤ b.toInt) := fun hle =>
        Bool.false_ne_true (h.symm.trans (BitVec.sle_iff_toInt_le.mpr hle))
      omega
    simp [BitVec.slt_iff_toInt_lt.mpr hlt]
  · have hle := BitVec.sle_iff_toInt_le.mp h
    have hnf : b.slt a = false := Bool.eq_false_iff.mpr fun hlt => by
      have := BitVec.slt_iff_toInt_lt.mp hlt; omega
    simp [hnf]

private def slvsAbsHiNormalQbe (u e kBV : BitVec 64) : BitVec 64 :=
  let e_top := e + kBV
  if kBV ≤ 52#64 then
    ((e_top + 1023#64) <<< 52) ||| ((u <<< ((52#64 - kBV).toNat % 64)) &&& 0xFFFFFFFFFFFFF#64)
  else
    let sh := (kBV - 52#64).toNat % 64
    let mask := (1#64 <<< sh) - 1#64
    let nz := if (u &&& mask) != 0#64 then 1#64 else 0#64
    let s0 := (u >>> sh) + nz
    if 0x0020000000000000#64 ≤ s0 then
      if (1023#64 : BitVec 64).slt (e_top + 1#64) then 0x7FF0000000000000#64
      else ((e_top + 1#64 + 1023#64) <<< 52) ||| (0x0010000000000000#64 &&& 0xFFFFFFFFFFFFF#64)
    else
      ((e_top + 1023#64) <<< 52) ||| (s0 &&& 0xFFFFFFFFFFFFF#64)

private def slvsAbsHiSubVal (u e : BitVec 64) : BitVec 64 :=
  let s_sub := e + 1074#64
  if (0#64 : BitVec 64).sle s_sub then u <<< (s_sub.toNat % 64)
  else
    let rsh := (0#64 - s_sub).toNat % 64
    let mask := (1#64 <<< rsh) - 1#64
    let nz := if (u &&& mask) != 0#64 then 1#64 else 0#64
    (u >>> rsh) + nz

private def slvsAbsHiSubnormQbe (u e : BitVec 64) : BitVec 64 :=
  let sub := slvsAbsHiSubVal u e
  if 0x0010000000000000#64 ≤ sub then 0x0010000000000000#64 else sub

private def slvsAbsHiModelQbe (u e : BitVec 64) : BitVec 64 :=
  if u == 0#64 then 0#64
  else
    let k := 63#64 - u.clz
    let e_top := e + k
    if (1023#64 : BitVec 64).slt e_top then 0x7FF0000000000000#64
    else if e_top.slt (BitVec.ofInt 64 (-1074)) then 1#64
    else if (BitVec.ofInt 64 (-1022)).sle e_top then slvsAbsHiNormalQbe u e k
    else slvsAbsHiSubnormQbe u e

private theorem slvsAbsHiModelQbe_eq {u e : BitVec 64}
    (huLt : u.toNat < 2 ^ 61) (heB : e.toInt.natAbs ≤ 2 ^ 29) :
    slvsAbsHiModelQbe u e = slvsAbsHiModel u e := by
  unfold slvsAbsHiModelQbe slvsAbsHiModel
  by_cases hu0 : (u == 0#64) = true
  · simp [hu0]
  · simp only [hu0, Bool.false_eq_true, ↓reduceIte]
    have huNe : u ≠ 0#64 := fun h => hu0 (beq_iff_eq.mpr h)
    obtain ⟨hclzLe, hpowLo, _⟩ := abs_bv64_clz_props huNe
    let kBV := 63#64 - u.clz
    have hkN : kBV.toNat = 63 - u.clz.toNat := by
      dsimp only [kBV]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change _ ≤ 63; omega)]; rfl
    have hkLe60 : kBV.toNat ≤ 60 := Classical.byContradiction fun hgt => by
      have h261 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
      have hge61 : 61 ≤ 63 - u.clz.toNat := by omega
      have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge61; omega
    have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
    have h264I : (2 ^ 64 : Int) = 18446744073709551616 := by decide
    have hkI : kBV.toInt = Int.ofNat kBV.toNat := by
      have h := BitVec.toInt_eq_toNat_cond kBV
      simp only [show 2 * kBV.toNat < 2 ^ 64 by omega, ↓reduceIte] at h
      simpa [Int.ofNat_eq_natCast] using h
    have hetI : (e + kBV).toInt = e.toInt + Int.ofNat kBV.toNat := by
      rw [BitVec.toInt_add, hkI]; simp only [Int.ofNat_eq_natCast]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    by_cases hovf : (1023#64 : BitVec 64).slt (e + (63#64 - u.clz)) = true
    · rw [ite_eq_left hovf, ite_eq_left hovf]
    · rw [ite_eq_right hovf, ite_eq_right hovf]
      by_cases htiny : (e + (63#64 - u.clz)).slt (BitVec.ofInt 64 (-1074)) = true
      · rw [ite_eq_left htiny, ite_eq_left htiny]
      · rw [ite_eq_right htiny, ite_eq_right htiny, bv64_sle_eq_not_slt]
        by_cases hnorm : (!(e + (63#64 - u.clz)).slt (BitVec.ofInt 64 (-1022))) = true
        · rw [ite_eq_left hnorm, ite_eq_left hnorm]
          unfold slvsAbsHiNormalQbe slvsAbsHiNormal
          dsimp only
          have hovfF : (1023#64 : BitVec 64).slt (e + (63#64 - u.clz)) = false :=
            Bool.eq_false_iff.mpr hovf
          by_cases hk52 : 63#64 - u.clz ≤ 52#64
          · rw [ite_eq_left hk52, ite_eq_left hk52]; dsimp only
            rw [hovfF, ite_eq_right (by decide)]
            have hlt64 : (52#64 - (63#64 - u.clz)).toNat < 64 := by
              rw [BitVec.toNat_sub_of_le hk52]; show 52 - kBV.toNat < 64; omega
            rw [Nat.mod_eq_of_lt hlt64, BitVec.shiftLeft_eq', BitVec.shiftLeft_eq']; rfl
          · rw [ite_eq_right hk52, ite_eq_right hk52]
            have hkGt52 : 52 < kBV.toNat := by
              rw [BitVec.le_def] at hk52; change ¬(kBV.toNat ≤ 52) at hk52; omega
            have hlt64 : (63#64 - u.clz - 52#64).toNat < 64 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 52 ≤ kBV.toNat; omega)]
              show kBV.toNat - 52 < 64; omega
            rw [Nat.mod_eq_of_lt hlt64, ← BitVec.shiftLeft_eq', ← BitVec.ushiftRight_eq']
            let s0 := u >>> (63#64 - u.clz - 52#64) +
              if (u &&& 1#64 <<< (63#64 - u.clz - 52#64) - 1#64 != 0#64) = true then 1#64 else 0#64
            by_cases hcar : 0x0020000000000000#64 ≤ s0
            · rw [ite_eq_left hcar, ite_eq_left hcar]; dsimp only
              by_cases hov2 : (1023#64 : BitVec 64).slt (e + (63#64 - u.clz) + 1#64) = true
              · rw [ite_eq_left hov2, ite_eq_left hov2]
              · rw [ite_eq_right hov2, ite_eq_right hov2, BitVec.shiftLeft_eq']; rfl
            · rw [ite_eq_right hcar, ite_eq_right hcar]; dsimp only
              rw [hovfF, ite_eq_right Bool.false_ne_true, BitVec.shiftLeft_eq']; rfl
        · rw [ite_eq_right hnorm, ite_eq_right hnorm]
          unfold slvsAbsHiSubnormQbe slvsAbsHiSubVal slvsAbsHiSubnorm
          dsimp only
          rw [bv64_sle_eq_not_slt]
          have hgeTiny : -1074 ≤ e.toInt + Int.ofNat kBV.toNat := by
            have h : ¬(e.toInt + Int.ofNat kBV.toNat < -1074) := fun hlt =>
              htiny (BitVec.slt_iff_toInt_lt.mpr (by
                rw [hetI, show (BitVec.ofInt 64 (-1074)).toInt = -1074 by decide]; exact hlt))
            simp only [Int.ofNat_eq_natCast] at h ⊢; omega
          have hltNorm : e.toInt + Int.ofNat kBV.toNat < -1022 := by
            have hst : (e + kBV).slt (BitVec.ofInt 64 (-1022)) = true := by
              cases hb : (e + kBV).slt (BitVec.ofInt 64 (-1022))
              · rw [hb] at hnorm; exact absurd rfl hnorm
              · rfl
            have h := BitVec.slt_iff_toInt_lt.mp hst
            rw [hetI, show (BitVec.ofInt 64 (-1022)).toInt = -1022 by decide] at h; exact h
          have hsSubI : (e + 1074#64).toInt = e.toInt + 1074 := by
            rw [BitVec.toInt_add, show (1074#64 : BitVec 64).toInt = 1074 from rfl,
              Int.bmod_eq_of_le (by omega) (by omega)]
          have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
          by_cases hsNN : (!(e + 1074#64).slt 0#64) = true
          · simp only [hsNN, ↓reduceIte]
            have hsGe0 : 0 ≤ e.toInt + 1074 := by
              have hnf : (e + 1074#64).slt 0#64 = false := by
                rw [Bool.not_eq_true'] at hsNN; exact hsNN
              have h : ¬(e.toInt + 1074 < 0) := fun hlt =>
                Bool.false_ne_true (hnf.symm.trans (BitVec.slt_iff_toInt_lt.mpr (by
                  rw [hsSubI, show (0#64 : BitVec 64).toInt = 0 from rfl]; exact hlt)))
              omega
            have hlt64 : (e + 1074#64).toNat < 64 := by
              have hxt := BitVec.toInt_eq_toNat_cond (e + 1074#64)
              have hlt := (e + 1074#64).isLt
              rw [hsSubI] at hxt; simp only [Int.ofNat_eq_natCast] at hltNorm
              split at hxt <;> omega
            rw [Nat.mod_eq_of_lt hlt64, BitVec.shiftLeft_eq']
          · simp only [hsNN, Bool.false_eq_true, ↓reduceIte]
            have hsLt0 : e.toInt + 1074 < 0 := by
              have hst : (e + 1074#64).slt 0#64 = true := by
                cases hb : (e + 1074#64).slt 0#64
                · rw [hb] at hsNN; exact absurd rfl hsNN
                · rfl
              have h := BitVec.slt_iff_toInt_lt.mp hst
              rw [hsSubI, show (0#64 : BitVec 64).toInt = 0 from rfl] at h; exact h
            have hlt64 : (0#64 - (e + 1074#64)).toNat < 64 := by
              have h := abs_bv64_abs_toNat (e + 1074#64) (by rw [hsSubI]; omega)
              rw [ite_eq_left (by rw [hsSubI]; exact hsLt0)] at h
              rw [h, hsSubI]; simp only [Int.ofNat_eq_natCast] at hgeTiny; omega
            rw [Nat.mod_eq_of_lt hlt64, ← BitVec.shiftLeft_eq', ← BitVec.ushiftRight_eq']

private theorem abs_hi_post_of_eq {u : Nat} {e : Int} {a b : BitVec 64}
    (heq : a = b) (hb : AbsHiPost u e b) : AbsHiPost u e a := heq ▸ hb

private theorem wp_join1_pure_abs {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

/-! ## 3. `slvs2_ball_abs_hi_f64_bits_wp` (fn 17) -/

private theorem bv64_norm_case_eq {u e : BitVec 64}
    (hu0 : ¬(u = 0#64))
    (hovf : ¬((1023#64 : BitVec 64).slt (e + (63#64 - u.clz)) = true))
    (htiny : ¬((e + (63#64 - u.clz)).slt (BitVec.ofInt 64 (-1074)) = true))
    (hnorm : (BitVec.ofInt 64 (-1022)).sle (e + (63#64 - u.clz)) = true) :
    slvsAbsHiModelQbe u e = slvsAbsHiNormalQbe u e (63#64 - u.clz) := by
  unfold slvsAbsHiModelQbe
  have hbeq : (u == 0#64) = false := beq_false_of_ne hu0
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hovf, htiny, hnorm]

private theorem bv64_subnorm_case_eq {u e : BitVec 64}
    (hu0 : ¬(u = 0#64))
    (hovf : ¬((1023#64 : BitVec 64).slt (e + (63#64 - u.clz)) = true))
    (htiny : ¬((e + (63#64 - u.clz)).slt (BitVec.ofInt 64 (-1074)) = true))
    (hsub : ¬((BitVec.ofInt 64 (-1022)).sle (e + (63#64 - u.clz)) = true)) :
    slvsAbsHiModelQbe u e = slvsAbsHiSubnormQbe u e := by
  unfold slvsAbsHiModelQbe
  have hbeq : (u == 0#64) = false := beq_false_of_ne hu0
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hovf, htiny, hsub]

public theorem slvs2_ball_abs_hi_f64_bits_wp (Γ : Env) :
    ∀ xs m Q X, slvs2BallAbsHiF64BitsSpec xs m Q X →
      Func.wp Γ slvs_ball_abs_hi_f64_bits.body xs m Q X := by
  dsimp [slvs_ball_abs_hi_f64_bits]
  rintro ⟨aPtr, ⟨⟩⟩ m Q X ⟨wa, R, ⟨hldM, hldR, hldE, hWfA⟩, _, hQ⟩
  unfold Func.wp slvs_ball_abs_hi_f64_bits_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, hldR, ?_⟩
      sym =>
        fsteps_nogrp
        · tactic => intro _; decide
        · tactic => intro hne; exact absurd hc hne
        · ftactic =>
            have hfin : wa.rad_m ≠ fb64IndetRad := hc
            have hwfF := hWfA.resolve_left hfin
            have hmaxMid : wa.mid_m.toInt.natAbs < 2 ^ 60 := by
              have h := hwfF.1; unfold fb64MaxMid at h
              have h1 : ((1 <<< 60 : Int) - 1) = 2 ^ 60 - 1 := by decide
              rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
            have hmaxRad : wa.rad_m.toNat < 2 ^ 30 := by
              have h := hwfF.2.1; unfold fb64MaxRad at h; omega
            have hmaxExp : wa.exp.toInt.natAbs ≤ 2 ^ 29 := by
              have h := hwfF.2.2; unfold fb64MaxExp at h
              have h1 : (1 <<< 29 : Int) = 2 ^ 29 := by decide
              rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
            have hsext : (wa.exp.signExtend 64).toInt = wa.exp.toInt :=
              BitVec.toInt_signExtend_of_le (by decide)
            have hrN : (wa.rad_m.setWidth 64).toNat = wa.rad_m.toNat :=
              abs_bv32_setWidth64_toNat wa.rad_m
            have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
            have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
            have h260 : (2 ^ 60 : Nat) = 1152921504606846976 := by decide
            have h261 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
            have habsN : (if wa.mid_m.toInt < 0 then 0#64 - wa.mid_m else wa.mid_m).toNat =
                wa.mid_m.toInt.natAbs := abs_bv64_abs_toNat wa.mid_m (by omega)
            refine ⟨_, hldM, ?_⟩; sym => fsteps_nogrp; ftactic =>
            refine ⟨_, hldE, ?_⟩
            let amBV := if wa.mid_m.toInt < 0 then 0#64 - wa.mid_m else wa.mid_m
            let uBV := amBV + wa.rad_m.setWidth 64
            have huN : uBV.toNat = wa.mid_m.toInt.natAbs + wa.rad_m.toNat := by
              dsimp only [uBV, amBV]
              rw [BitVec.toNat_add, habsN, hrN, Nat.mod_eq_of_lt (by omega)]
            have hSound : AbsHiPost (wa.mid_m.toInt.natAbs + wa.rad_m.toNat) wa.exp.toInt
                (slvsAbsHiModelQbe uBV (wa.exp.signExtend 64)) := by
              have h := slvsAbsHiModel_sound (u := uBV) (e := wa.exp.signExtend 64)
                (by omega) (by rw [hsext]; exact hmaxExp)
              rw [← slvsAbsHiModelQbe_eq (by omega) (by rw [hsext]; exact hmaxExp)] at h
              rw [huN, hsext] at h; exact h
            clear hmaxMid hmaxRad hmaxExp hsext hrN h263 h264 h260 h261
              habsN hwfF hWfA huN hldM hldR hldE
            have hm1074 : BitVec.signExtend 64 (-1074 : BitVec 32) = BitVec.ofInt 64 (-1074) := by
              decide
            have hm1022 : BitVec.signExtend 64 (-1022 : BitVec 32) = BitVec.ofInt 64 (-1022) := by
              decide
            have h63 : (63 : BitVec 64) = 63#64 := rfl
            sym => fsteps_nogrp; ftactic =>
            refine wp_join1_pure_abs amBV ?_ (fun J hJ => ?_)
            · intro _
              sym =>
                fsteps_nogrp
                · tactic => intro h; exact absurd h hfin
                · tactic =>
                    intro _
                    refine abs_hi_post_of_eq ?_ hSound
                    unfold slvsAbsHiModelQbe
                    have h0 : (uBV == 0#64) = true := beq_iff_eq.mpr hc
                    simp only [h0, ↓reduceIte]; rfl
                · tactic => intro h; exact absurd h hfin
                · tactic =>
                    rename_i hcU; intro _
                    refine abs_hi_post_of_eq ?_ hSound
                    unfold slvsAbsHiModelQbe
                    have h0 : (uBV == 0#64) = false := beq_false_of_ne hcU
                    dsimp only [uBV]; rw [h63] at hc
                    simp only [show (amBV + BitVec.setWidth 64 wa.rad_m == 0#64) = false from h0,
                      Bool.false_eq_true, ↓reduceIte, hc]; rfl
                · tactic => intro h; exact absurd h hfin
                · tactic =>
                    rename_i hcU hcOvf; intro _
                    refine abs_hi_post_of_eq ?_ hSound
                    unfold slvsAbsHiModelQbe
                    have h0 : (uBV == 0#64) = false := beq_false_of_ne hcU
                    dsimp only [uBV]; rw [h63] at hcOvf hc; rw [hm1074] at hc
                    simp only [show (amBV + BitVec.setWidth 64 wa.rad_m == 0#64) = false from h0,
                      Bool.false_eq_true, ↓reduceIte, hcOvf, hc]; rfl
                · ftactic =>
                    -- Normal branch: e_top >= -1022
                    rename_i hcU hcOvf hcTiny
                    rw [h63] at hcOvf hcTiny hc
                    rw [hm1074] at hcTiny; rw [hm1022] at hc
                    rw [bv64_norm_case_eq hcU (by rw [hcOvf]; decide) (by rw [hcTiny]; decide)
                      hc] at hSound
                    clear hcU hcOvf hcTiny hc hm1074 hm1022 h63
                    sym =>
                      fsteps
                      all_goals tactic =>
                        first
                        | (intro h; exact absurd h hfin)
                        | (intro _
                           refine abs_hi_post_of_eq ?_ hSound
                           clear hSound hQ hfin
                           unfold slvsAbsHiNormalQbe
                           clear_value amBV
                           try simp only [BitVec.le_def, bne_iff_ne] at *
                           try simp_all
                           try simp only [nat_ushr_mod_2p64] at *
                           try simp_all
                           first
                           | done
                           | (intro h; exfalso; omega)
                           | (split <;> first
                              | (exfalso; omega)
                              | (split <;> first | (exfalso; omega) | rfl)
                              | rfl)
                           | rfl)
                · ftactic =>
                    -- Subnormal branch: -1074 <= e_top < -1022
                    rename_i hcU hcOvf hcTiny
                    rw [h63] at hcOvf hcTiny hc
                    rw [hm1074] at hcTiny; rw [hm1022] at hc
                    rw [bv64_subnorm_case_eq hcU (by rw [hcOvf]; decide) (by rw [hcTiny]; decide)
                      (by rw [hc]; decide)] at hSound
                    clear hcU hcOvf hcTiny hc hm1074 hm1022 h63
                    generalize huE : amBV + wa.rad_m.setWidth 64 = u at hSound ⊢
                    generalize heE : wa.exp.signExtend 64 = e at hSound ⊢
                    clear huE heE; clear_value amBV
                    generalize hSubEq : slvsAbsHiSubVal u e = subVal
                    refine wp_join1_pure_abs (t := i64) subVal ?_ (fun Jsub hJsub => ?_)
                    · intro _
                      refine ⟨fun hge => ?_, fun hlt => ?_⟩
                      · dsimp only [liftCmp, CmpOp.evalBits, vals, Arg.val] at hge
                        refine hQ _ (fun h => absurd h hfin) (fun _ =>
                          abs_hi_post_of_eq ?_ hSound)
                        unfold slvsAbsHiSubnormQbe; rw [hSubEq]
                        have hle : (0x0010000000000000#64 : BitVec 64) ≤ subVal :=
                          BitVec.ule_iff_le.mp hge
                        change 0x0010000000000000#64 =
                          if 0x0010000000000000#64 ≤ subVal then 0x0010000000000000#64
                          else subVal
                        rw [ite_eq_left hle]
                      · dsimp only [liftCmp, CmpOp.evalBits, vals, Arg.val] at hlt
                        refine hQ _ (fun h => absurd h hfin) (fun _ =>
                          abs_hi_post_of_eq ?_ hSound)
                        unfold slvsAbsHiSubnormQbe; rw [hSubEq]
                        have hnot : ¬((0x0010000000000000#64 : BitVec 64) ≤ subVal) := fun h => by
                          have ht : BitVec.ule 4503599627370496 subVal = true :=
                            BitVec.ule_iff_le.mpr h
                          rw [ht] at hlt; cases hlt
                        change subVal =
                          if 0x0010000000000000#64 ≤ subVal then 0x0010000000000000#64
                          else subVal
                        rw [ite_eq_right hnot]
                    · clear hSound hQ hfin
                      have h0s : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := rfl
                      refine ⟨fun hsGe => ?_, fun hsLt => ?_⟩
                      · dsimp only [liftCmp, CmpOp.evalBits, lift2, vals, Arg.val] at hsGe ⊢
                        rw [h0s] at hsGe
                        have heq : u <<< ((e + 1074#64).toNat % 64) = subVal := by
                          rw [← hSubEq]; unfold slvsAbsHiSubVal; dsimp only; rw [ite_eq_left hsGe]
                        change Jsub (u <<< ((e + 1074#64).toNat % 64), ()) m
                        rw [heq]; exact hJsub
                      · dsimp only [liftCmp, CmpOp.evalBits, lift2, vals, Arg.val] at hsLt ⊢
                        rw [h0s] at hsLt
                        have hsLt' : ¬((0#64 : BitVec 64).sle (e + 1074#64) = true) := fun ht => by
                          rw [ht] at hsLt; cases hsLt
                        let rsh := (0#64 - (e + 1074#64)).toNat % 64
                        let mask := (1#64 <<< rsh) - 1#64
                        generalize hNzEq : (if (u &&& mask) != 0#64 then 1#64 else 0#64) = nzVal
                        refine wp_join1_pure_abs (t := i64) nzVal ?_ (fun Jnz hJnz => ?_)
                        · intro _
                          dsimp only [Blocks.get, lift2, vals, Arg.val]
                          rw [h0s]
                          have heq : (u >>> rsh) + nzVal = subVal := by
                            rw [← hSubEq, ← hNzEq]; dsimp only [mask, rsh]
                            unfold slvsAbsHiSubVal; dsimp only; rw [ite_eq_right hsLt']
                          change Jsub ((u >>> rsh) + nzVal, ()) m
                          rw [heq]; exact hJsub
                        · refine ⟨fun hne => ?_, fun h0 => ?_⟩
                          · dsimp only [liftCmp, CmpOp.evalBits, lift2, vals, Arg.val] at hne ⊢
                            rw [h0s] at hne
                            have hne' : ((u &&& mask) != 0#64) = true :=
                              bne_iff_ne.mpr (of_decide_eq_true hne)
                            have heq : (1#64 : BitVec 64) = nzVal := by
                              rw [← hNzEq, ite_eq_left hne']
                            change Jnz (1#64, ()) m
                            rw [heq]; exact hJnz
                          · dsimp only [liftCmp, CmpOp.evalBits, lift2, vals, Arg.val] at h0 ⊢
                            rw [h0s] at h0
                            have h0' : ¬(((u &&& mask) != 0#64) = true) := fun h =>
                              Bool.false_ne_true (h0.symm.trans (decide_eq_true (bne_iff_ne.mp h)))
                            have heq : (0#64 : BitVec 64) = nzVal := by
                              rw [← hNzEq, ite_eq_right h0']
                            change Jnz (0#64, ()) m
                            rw [heq]; exact hJnz
            · sym =>
                fsteps
                · tactic =>
                    have hneg : wa.mid_m.toInt < 0 := BitVec.slt_iff_toInt_lt.mp (by assumption)
                    have heq : 0#64 - wa.mid_m = amBV := (ite_eq_left hneg).symm
                    simpa [heq] using hJ
                · tactic =>
                    have hnn : ¬(wa.mid_m.toInt < 0) := fun h =>
                      Bool.false_ne_true
                        ((by assumption : wa.mid_m.slt 0#64 = false).symm.trans
                          (BitVec.slt_iff_toInt_lt.mpr h))
                    have heq : wa.mid_m = amBV := (ite_eq_right hnn).symm
                    simpa [heq] using hJ

#assert_std3 slvs2_ball_abs_hi_f64_bits_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2AbsF64Wp
