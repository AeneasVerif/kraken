/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_require_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_from_limbs
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_from_limbs
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_int
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_bitwise
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_shl
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_shr
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_dec_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add_one
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_bits
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_slow
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_conv

import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Shared FrameCalc Helpers for `L2d` (`BigNum` `Proof5` and `Proof6`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

public theorem l2d_preservesMeta_trans {st2 st1 st0 : RtC0State}
    (h21 : st2.PreservesMeta st1) (h10 : st1.PreservesMeta st0) :
    st2.PreservesMeta st0 := by
  simp only [RtC0State.PreservesMeta] at h21 h10 ⊢
  grind

public theorem l2d_limbLenNat_add_one_le (n m : Nat) (h : n ≤ m) :
    limbLenNat n + 1 ≤ limbLenNat m + 1 := by
  have hMono := limbLenNat_mono h
  omega

public theorem limbLenNat_le_of_lt_pow {n k : Nat} (h : n < 2 ^ (64 * k)) :
    limbLenNat n ≤ k := by
  refine Nat.le_of_not_lt fun hgt => ?_
  have hpos : 0 < n := limbLenNat_pos_iff.mp (by omega)
  have hp := pow_le_of_limbLenNat hpos
  have hge : 2 ^ (64 * k) ≤ 2 ^ (64 * (limbLenNat n - 1)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

public theorem bv64_clz_le_63 {v : BitVec 64} (hv : v ≠ 0#64) : v.clz.toNat ≤ 63 := by
  have hvNat : v.toNat ≠ 0 := fun h => hv (BitVec.eq_of_toNat_eq h)
  delta BitVec.clz
  simp [hvNat]

public theorem l2d_bv64_encodeNat (n : Nat) (h : n < 2 ^ 63) :
    BitVec.ofNat 64 n <<< (1 : BitVec 64) ||| 1 = BitVec.ofNat 64 (2 * n + 1) := by
  have hlt : (BitVec.ofNat 64 n).toNat < 2 ^ 63 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact h
  have henc := bv64_ofNat_small_enc hlt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at henc
  exact henc

public theorem bigNumRtInv_eq (rt : BitVec 64) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) :
    bigNumRtInv rt st scr scrLimbs =
      (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
        array64 scr scrLimbs) :=
  rfl

public theorem canAllocBytes_iff (st : RtC0State) (bytes : Nat) :
    canAllocBytes st bytes ↔ (st.hasFree bytes ∨ bytes ≤ st.rem) :=
  Iff.rfl

public theorem natRep_shr_ge_pow63_zero {a : BitVec 64} {aVal bVal : Nat} {objs : List LcnfObj}
    (ha : natRep a aVal objs) (hb : 2 ^ 63 ≤ bVal) : aVal >>> bVal = 0 := by
  have hlen : limbLenNat aVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep ha
  have hlt : aVal < 2 ^ (64 * limbLenNat aVal) := limbLenNat_lt_pow
  have hexp : 64 * limbLenNat aVal ≤ bVal := by
    have : mpzMaxLimbs = 33554429 := rfl
    have : 2 ^ 63 = (9223372036854775808 : Nat) := by decide
    omega
  have hpow : 2 ^ (64 * limbLenNat aVal) ≤ 2 ^ bVal := Nat.pow_le_pow_right (by omega) hexp
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)

public theorem nat_shr_eq_zero_of_limbLen_le {aVal w bs : Nat} (hw : limbLenNat aVal ≤ w) :
    aVal >>> (64 * w + bs) = 0 := by
  have hlt : aVal < 2 ^ (64 * limbLenNat aVal) := limbLenNat_lt_pow
  have hpow : 2 ^ (64 * limbLenNat aVal) ≤ 2 ^ (64 * w + bs) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)

public theorem limbLenNat_shr_le (aVal w bs : Nat) :
    limbLenNat (aVal >>> (64 * w + bs)) ≤ limbLenNat aVal - w := by
  by_cases hw : limbLenNat aVal ≤ w
  · rw [nat_shr_eq_zero_of_limbLen_le hw, limbLenNat_zero]
    omega
  · have hlt : aVal < 2 ^ (64 * limbLenNat aVal) := limbLenNat_lt_pow
    have hsplit : 2 ^ (64 * limbLenNat aVal) =
        2 ^ (64 * (limbLenNat aVal - w)) * 2 ^ (64 * w) := by
      rw [← Nat.pow_add, ← Nat.mul_add]
      congr 2; omega
    have hpow : 2 ^ (64 * w) ≤ 2 ^ (64 * w + bs) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hdiv : aVal >>> (64 * w + bs) < 2 ^ (64 * (limbLenNat aVal - w)) := by
      rw [Nat.shiftRight_eq_div_pow]
      have hdiv0 : aVal / 2 ^ (64 * w + bs) ≤ aVal / 2 ^ (64 * w) :=
        Nat.div_le_div_left hpow (Nat.pow_pos (by omega))
      refine Nat.lt_of_le_of_lt hdiv0 ?_
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← hsplit]
      exact hlt
    exact limbLenNat_le_of_lt_pow hdiv

public theorem limbLenNat_shl_le {aVal bVal : Nat} (_ : 0 < aVal) :
    limbLenNat (aVal <<< bVal) ≤ limbLenNat aVal + bVal / 64 + 1 := by
  have hlt : aVal < 2 ^ (64 * limbLenNat aVal) := limbLenNat_lt_pow
  have hltShl : aVal <<< bVal < 2 ^ (64 * (limbLenNat aVal + bVal / 64 + 1)) := by
    rw [Nat.shiftLeft_eq]
    have hpow1 : aVal * 2 ^ bVal < 2 ^ (64 * limbLenNat aVal) * 2 ^ bVal :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega))
    rw [← Nat.pow_add] at hpow1
    have hexp : 64 * limbLenNat aVal + bVal ≤ 64 * (limbLenNat aVal + bVal / 64 + 1) := by omega
    exact Nat.lt_of_lt_of_le hpow1 (Nat.pow_le_pow_right (by omega) hexp)
  exact limbLenNat_le_of_lt_pow hltShl

public theorem limbLenNat_land_le (aVal bVal : Nat) :
    limbLenNat (aVal.land bVal) ≤ min (limbLenNat aVal) (limbLenNat bVal) := by
  have hle1 : aVal.land bVal ≤ aVal := Nat.and_le_left
  have hle2 : aVal.land bVal ≤ bVal := by
    change aVal &&& bVal ≤ bVal
    exact Nat.and_comm aVal bVal ▸ Nat.and_le_left
  have hm1 := limbLenNat_mono hle1
  have hm2 := limbLenNat_mono hle2
  omega

public theorem limbLenNat_lor_le (aVal bVal : Nat) :
    limbLenNat (aVal.lor bVal) ≤ max (limbLenNat aVal) (limbLenNat bVal) := by
  have hlt1 : aVal < 2 ^ (64 * max (limbLenNat aVal) (limbLenNat bVal)) :=
    Nat.lt_of_lt_of_le limbLenNat_lt_pow (Nat.pow_le_pow_right (by omega) (by omega))
  have hlt2 : bVal < 2 ^ (64 * max (limbLenNat aVal) (limbLenNat bVal)) :=
    Nat.lt_of_lt_of_le limbLenNat_lt_pow (Nat.pow_le_pow_right (by omega) (by omega))
  have hlor : aVal.lor bVal < 2 ^ (64 * max (limbLenNat aVal) (limbLenNat bVal)) :=
    Nat.or_lt_two_pow hlt1 hlt2
  exact limbLenNat_le_of_lt_pow hlor

public theorem limbLenNat_xor_le (aVal bVal : Nat) :
    limbLenNat (aVal.xor bVal) ≤ max (limbLenNat aVal) (limbLenNat bVal) := by
  have hlt1 : aVal < 2 ^ (64 * max (limbLenNat aVal) (limbLenNat bVal)) :=
    Nat.lt_of_lt_of_le limbLenNat_lt_pow (Nat.pow_le_pow_right (by omega) (by omega))
  have hlt2 : bVal < 2 ^ (64 * max (limbLenNat aVal) (limbLenNat bVal)) :=
    Nat.lt_of_lt_of_le limbLenNat_lt_pow (Nat.pow_le_pow_right (by omega) (by omega))
  have hxor : aVal.xor bVal < 2 ^ (64 * max (limbLenNat aVal) (limbLenNat bVal)) :=
    Nat.xor_lt_two_pow hlt1 hlt2
  exact limbLenNat_le_of_lt_pow hxor

public theorem nat_clz_small_eq {v : BitVec 64} (hv : 0 < v.toNat) (hlt : v.toNat < 2 ^ 63) :
    ((63#64 - v.clz) <<< (1 : BitVec 64) ||| 1) = BitVec.ofNat 64 (2 * v.toNat.log2 + 1) := by
  have hne : ([v] : List (BitVec 64)) ≠ [] := by simp
  have hvNe : v ≠ 0#64 := fun h => by subst h; simp at hv
  have hlast : ([v] : List (BitVec 64)).getLast hne ≠ 0#64 := by simpa using hvNe
  have hlog := limbsVal_log2 hne hlast
  simp only [List.length_singleton, List.getLast_singleton, limbsVal_cons, limbsVal_nil,
    Nat.mul_zero, Nat.add_zero] at hlog
  have hclzLt : v.clz.toNat ≤ 63 := bv64_clz_le_63 hvNe
  have hsub : (63#64 - v.clz).toNat = v.toNat.log2 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have hlogLt : v.toNat.log2 < 2 ^ 63 := by omega
  have hbv : 63#64 - v.clz = BitVec.ofNat 64 v.toNat.log2 := by
    apply BitVec.eq_of_toNat_eq
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hbv]
  exact l2d_bv64_encodeNat v.toNat.log2 hlogLt

public theorem nat_clz_boxed_eq {limbs : List (BitVec 64)} {aVal : Nat}
    (hne : limbs ≠ []) (hlast : limbs.getLast hne ≠ 0#64) (hval : limbsVal limbs = aVal)
    (hlenMax : limbs.length ≤ mpzMaxLimbs) :
    (((BitVec.ofNat 64 limbs.length * 64#64 - 1#64) - (limbs.getLast hne).clz) <<<
        (1 : BitVec 64) ||| 1) =
      BitVec.ofNat 64 (2 * aVal.log2 + 1) := by
  have hlog := limbsVal_log2 hne hlast
  rw [hval] at hlog
  have hlenPos : 0 < limbs.length := List.length_pos_iff.mpr hne
  have hmpz : mpzMaxLimbs = 33554429 := rfl
  have hclzLt : (limbs.getLast hne).clz.toNat ≤ 63 := bv64_clz_le_63 hlast
  have haValLog : aVal.log2 = 64 * limbs.length - 1 - (limbs.getLast hne).clz.toNat := hlog
  have hsub : (BitVec.ofNat 64 limbs.length * 64#64 - 1#64) - (limbs.getLast hne).clz =
      BitVec.ofNat 64 aVal.log2 := by
    apply BitVec.eq_of_toNat_eq
    rw [haValLog]
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have hmul : limbs.length * 64 < 2 ^ 64 := by omega
    have hmod1 : limbs.length * 64 % 2 ^ 64 = limbs.length * 64 := Nat.mod_eq_of_lt hmul
    rw [Nat.mod_eq_of_lt (by omega : limbs.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 64 < 2 ^ 64), hmod1]
    omega
  have hlogLt : aVal.log2 < 2 ^ 63 := by omega
  rw [hsub]
  exact l2d_bv64_encodeNat aVal.log2 hlogLt

public theorem natSmallEnc_shr_small {a b : BitVec 64} {aVal bVal : Nat}
    (haLt : aVal < 2 ^ 63) (ha : a = BitVec.ofNat 64 (2 * aVal + 1))
    (hbLt : bVal < 64) (hb : b = BitVec.ofNat 64 (2 * bVal + 1)) :
    (((a >>> (1 : BitVec 64)) >>> (b >>> (1 : BitVec 64))) <<< (1 : BitVec 64) ||| 1) =
      BitVec.ofNat 64 (2 * (aVal >>> bVal) + 1) := by
  have ha1 : a >>> (1 : BitVec 64) = BitVec.ofNat 64 aVal := by
    rw [ha]; exact natSmallEnc_ushiftRight1 haLt
  have hb1 : b >>> (1 : BitVec 64) = BitVec.ofNat 64 bVal := by
    rw [hb]; exact natSmallEnc_ushiftRight1 (by omega)
  rw [ha1, hb1]
  have hshr : BitVec.ofNat 64 aVal >>> BitVec.ofNat 64 bVal =
      BitVec.ofNat 64 (aVal >>> bVal) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 aVal >>> (BitVec.ofNat 64 bVal).toNat).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : aVal < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bVal < 2 ^ 64)]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le aVal bVal) (by omega))]
  have hshrLt : aVal >>> bVal < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.shiftRight_le aVal bVal) haLt
  rw [hshr]
  exact l2d_bv64_encodeNat (aVal >>> bVal) hshrLt

public theorem mpzNatCanon_of_alloc1 (p limb : BitVec 64) (val : Nat)
    (hwf0 : LcnfObj.Wf
      { addr := p, rc := 1#32, csSz := 24, other := 0, tag := mpzTag,
        cap := 1, arrSize := 1, limbs := [0#64] })
    (hlimb : limb.toNat = val) (hge : 2 ^ 63 ≤ val) :
    mpzNatCanon
      { addr := p, rc := 1#32, csSz := 24, other := 0, tag := mpzTag,
        cap := 1, arrSize := 1, limbs := [limb] } val := by
  have hne : limb ≠ 0#64 := by
    intro h; subst h; simp at hlimb; omega
  refine ⟨?_, rfl, rfl, rfl, by simp, by simp [mpzMaxLimbs], ?_, ?_, hge⟩
  · simpa [LcnfObj.Wf, LcnfObj.totalBytes] using hwf0
  · simpa using hne
  · simp [limbsVal_cons, limbsVal_nil, hlimb]

public theorem natSmallEnc_div64 {b : BitVec 64} {bVal : Nat}
    (hbLt : bVal < 2 ^ 63) (hb : b = BitVec.ofNat 64 (2 * bVal + 1)) :
    (b >>> (1 : BitVec 64)) >>> (6 : BitVec 64) = BitVec.ofNat 64 (bVal / 64) := by
  have hb1 : b >>> (1 : BitVec 64) = BitVec.ofNat 64 bVal := by
    rw [hb]; exact natSmallEnc_ushiftRight1 hbLt
  rw [hb1]
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 bVal >>> (6 : BitVec 64).toNat).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (6 : BitVec 64).toNat = 6 by decide,
    Nat.mod_eq_of_lt (by omega : bVal < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : bVal / 64 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]

public theorem natSmallEnc_mod64 {b : BitVec 64} {bVal : Nat}
    (hbLt : bVal < 2 ^ 63) (hb : b = BitVec.ofNat 64 (2 * bVal + 1)) :
    (b >>> (1 : BitVec 64)) &&& (63 : BitVec 64) = BitVec.ofNat 64 (bVal % 64) := by
  have hb1 : b >>> (1 : BitVec 64) = BitVec.ofNat 64 bVal := by
    rw [hb]; exact natSmallEnc_ushiftRight1 hbLt
  rw [hb1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (63 : BitVec 64).toNat = 63 by decide,
    Nat.mod_eq_of_lt (by omega : bVal < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : bVal % 64 < 2 ^ 64),
    show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

public theorem l2d_array64_append (a : BitVec 64) (xs1 xs2 : List (BitVec 64)) :
    (array64 a xs1 ⋆ array64 (a + BitVec.ofNat 64 (8 * xs1.length)) xs2) =
      array64 a (xs1 ++ xs2) := by
  have hs := array64_split2 a (xs1 ++ xs2) xs1.length (by simp)
  rw [List.take_left, List.drop_left] at hs
  exact hs.symm

public theorem bigNumRtWf_of_len {rt scr : BitVec 64} {st st' : RtC0State}
    {scrLimbs scrLimbs' : List (BitVec 64)}
    (hWf : BigNumRtWf rt st scr scrLimbs) (hBnd' : st'.Bounded48)
    (hlen : scrLimbs'.length = scrLimbs.length) :
    BigNumRtWf rt st' scr scrLimbs' := by
  rcases hWf with ⟨_, h1, h2, h3, h4, h5⟩
  refine ⟨hBnd', h1, h2, h3, ?_, ?_⟩ <;> omega

public theorem bv64_add_8_mul (base : BitVec 64) (n : Nat) :
    base + 8#64 * BitVec.ofNat 64 n = base + BitVec.ofNat 64 (8 * n) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod]

public theorem bv64_add_8_mul_add (base : BitVec 64) (n1 n2 : Nat) :
    base + 8#64 * (BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2) =
      base + BitVec.ofNat 64 (8 * n1) + BitVec.ofNat 64 (8 * n2) := by
  have h : BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 = BitVec.ofNat 64 (n1 + n2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
  rw [h, bv64_add_8_mul, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_add]

public theorem l2d_limbsVal_lt (xs : List (BitVec 64)) : limbsVal xs < 2 ^ (64 * xs.length) := by
  induction xs with
  | nil => simp [limbsVal_nil]
  | cons x xs ih =>
    rw [limbsVal_cons, List.length_cons, Nat.mul_succ, Nat.pow_add]
    have hx : x.toNat < 2 ^ 64 := x.isLt
    have hmul : 2 ^ 64 * limbsVal xs ≤ 2 ^ 64 * (2 ^ (64 * xs.length) - 1) :=
      Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt ih)
    have hpow : 1 ≤ 2 ^ (64 * xs.length) := Nat.pow_pos (by omega)
    omega

public theorem trimLenLoop_eq_limbLenNat (xs : List (BitVec 64)) (val : Nat)
    (hval : limbsVal (xs.take (limbLenNat val)) = val) (hle : limbLenNat val ≤ xs.length) :
    trimLenLoop xs (limbLenNat val) = limbLenNat val := by
  cases h : limbLenNat val with
  | zero => simp [trimLenLoop]
  | succ k =>
    have hlt : k < xs.length := by omega
    have hne : xs[k] ≠ 0#64 := by
      intro hx0
      have htake : xs.take (k + 1) = xs.take k ++ [xs[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      rw [h] at hval
      rw [htake, limbsVal_append, hx0, limbsVal_cons, limbsVal_nil] at hval
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero] at hval
      have hltPow : val < 2 ^ (64 * (xs.take k).length) := by
        rw [← hval]; exact l2d_limbsVal_lt (xs.take k)
      have htakeLen : (xs.take k).length = k := List.length_take_of_le (by omega)
      rw [htakeLen] at hltPow
      have := limbLenNat_le_of_lt_pow hltPow
      omega
    unfold trimLenLoop
    simp [List.getElem?_eq_getElem hlt, hne]

public theorem array64_append3 (a : BitVec 64) (xs1 xs2 xs3 : List (BitVec 64)) :
    (array64 a xs1 ⋆ array64 (a + BitVec.ofNat 64 (8 * xs1.length)) xs2 ⋆
        array64 (a + BitVec.ofNat 64 (8 * (xs1.length + xs2.length))) xs3) =
      array64 a (xs1 ++ xs2 ++ xs3) := by
  have h1 := l2d_array64_append a xs1 xs2
  have h2 := l2d_array64_append a (xs1 ++ xs2) xs3
  have hlen12 : (xs1 ++ xs2).length = xs1.length + xs2.length := List.length_append
  rw [← hlen12] at *
  rw [← h2, ← h1]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
