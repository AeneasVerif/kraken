/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_pow
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_mul
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_copy
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_from_limbs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Proof for `bn_nat_pow` (`Runtime.Proofs.BigNum.bn_nat_pow`)

Migrated `Γ`-parametric proof of `bn_nat_pow` against `bnNatPowSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

private c0_subexpr! bnNatPowMainExpr from bn_nat_pow_body at
  [ to_jnz 5, jnzF, to_group, entry ]

private c0_subexpr! bnNatPowMulExpr from bnNatPowMainExpr at
  [ to_jnz 3, jnzF, skip, body 0, to_jnz, jnzT, to_group, entry ]

private c0_subexpr! bnNatPowSqExpr from bnNatPowMainExpr at
  [ to_jnz 3, jnzF, skip, body 0, to_jnz, jnzT, to_group, body 0, to_group, entry ]

private theorem bn_nat_pow_mul_step {Γ : Env}
    (hMul : Γ.Has "bn_mul" bnMulSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {Q : Post [i64]} {X : XPost} (J1 : Cont [i64])
    (rt bufRes bufBase bufProd expBV rnBV bnBV : BitVec 64)
    (sliceNat prodLen tn resVal baseVal aVal bVal : Nat)
    (sResL sBaseL sProdL : List (BitVec 64)) (R_mul : Mem 64 → Prop) (mL : Mem 64)
    (hres_pos : 0 < resVal) (hbase_pos : 0 < baseVal)
    (heq : resVal * baseVal ^ expBV.toNat = aVal ^ bVal)
    (htn_ge : limbLenNat (aVal ^ bVal) ≤ tn)
    (_hexp_pos : 0 < expBV.toNat)
    (hrn_eq : rnBV = BitVec.ofNat 64 (limbLenNat resVal))
    (hbn_eq : bnBV = BitVec.ofNat 64 (limbLenNat baseVal))
    (hrn_le : limbLenNat resVal ≤ tn) (hbn_le : limbLenNat baseVal ≤ tn)
    (hpow_lt : aVal ^ bVal < 2 ^ (64 * tn))
    (hslice_ge : tn + 1 ≤ sliceNat) (hslice_lt : sliceNat < 2 ^ 64)
    (hprod_ge : sliceNat ≤ prodLen) (_hprod_lt : prodLen < 2 ^ 64)
    (hsResL : sResL.length = sliceNat) (hsBaseL : sBaseL.length = sliceNat)
    (hsProdL : sProdL.length = prodLen)
    (hresVal : limbsVal (sResL.take (limbLenNat resVal)) = resVal)
    (hbaseVal : limbsVal (sBaseL.take (limbLenNat baseVal)) = baseVal)
    (hmL : (array64 bufRes sResL ⋆ array64 bufBase sBaseL ⋆ array64 bufProd sProdL ⋆ R_mul) mL)
    (hJ1 : ∀ resVal1 sRes1 sProd1 m1,
      0 < resVal1 → resVal1 * baseVal ^ (2 * (expBV.toNat / 2)) = aVal ^ bVal →
      limbLenNat resVal1 ≤ tn → sRes1.length = sliceNat → sProd1.length = prodLen →
      limbsVal (sRes1.take (limbLenNat resVal1)) = resVal1 →
      (array64 bufRes sRes1 ⋆ array64 bufBase sBaseL ⋆ array64 bufProd sProd1 ⋆ R_mul) m1 →
      J1 (BitVec.ofNat 64 (limbLenNat resVal1), ()) m1) :
    wp Γ Q X (bnNatPowMulExpr rt bufRes (BitVec.ofNat 64 sliceNat) bufBase bufProd expBV rnBV bnBV
      (J1, ())) mL := by
  unfold bnNatPowMulExpr
  have htn_lt64 : tn < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_succ_le hslice_ge) hslice_lt
  c0_hstraight
  by_cases hodd : expBV.toNat % 2 = 1
  · have hne0 : (expBV &&& 1#64 != 0#64) = true := bne_iff_ne.mpr fun h => by
      have hto := congrArg BitVec.toNat h
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] at hto
      exact absurd hto (by rw [hodd]; decide)
    refine l2c_wp_jnz_true Γ hne0 ?_
    have hrb_le : resVal * baseVal ≤ aVal ^ bVal :=
      Nat.le_trans (Nat.mul_le_mul_left resVal
        (by simpa using Nat.pow_le_pow_right hbase_pos (show 1 ≤ expBV.toNat by omega)))
        (Nat.le_of_eq heq)
    have hrnbn_le : limbLenNat resVal + limbLenNat baseVal ≤ sliceNat :=
      Nat.le_trans
        (limbLenNat_add_le_of_mul_lt hres_pos hbase_pos (Nat.lt_of_le_of_lt hrb_le hpow_lt))
        hslice_ge
    have hrnbn_lt64 : limbLenNat resVal + limbLenNat baseVal < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hrnbn_le hslice_lt
    have hrn_to : rnBV.toNat = limbLenNat resVal := by
      rw [hrn_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hrn_le htn_lt64)]
    have hbn_to : bnBV.toNat = limbLenNat baseVal := by
      rw [hbn_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hbn_le htn_lt64)]
    c0_hstraight
    have hadd_rb : rnBV + bnBV = BitVec.ofNat 64 (limbLenNat resVal + limbLenNat baseVal) :=
      BitVec.eq_of_toNat_eq
        (by rw [BitVec.toNat_add, hrn_to, hbn_to, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnbn_lt64])
    refine l2c_wp_jnz_false Γ
      (hadd_rb ▸ bv64_ult_ofNat_false hslice_lt hrnbn_lt64 hrnbn_le) ?_
    apply bn_mul_call_wp Γ hMul (aXs := sResL) (bXs := sBaseL) (outXs := sProdL)
      (hrn_to ▸ hsResL ▸ Nat.le_trans hrn_le (Nat.le_of_succ_le hslice_ge))
      (hbn_to ▸ hsBaseL ▸ Nat.le_trans hbn_le (Nat.le_of_succ_le hslice_ge))
      (by rw [hrn_to, hbn_to, hsProdL]; exact Nat.le_trans hrnbn_le hprod_ge)
      (by rw [hrn_to, hbn_to]; exact hrnbn_lt64) (by framecalc using hmL)
    intro sProd1 mL1 hsProd1_len hprod1_le hprod1_val hmL1
    rw [hrn_to, hbn_to, hresVal, hbaseVal] at hprod1_le hprod1_val ⊢; dsimp only
    have hll_rb_le : limbLenNat (resVal * baseVal) ≤ tn :=
      Nat.le_trans (limbLenNat_mono hrb_le) htn_ge
    have hll_rb_to : (BitVec.ofNat 64 (limbLenNat (resVal * baseVal))).toNat =
        limbLenNat (resVal * baseVal) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hll_rb_le htn_lt64)]
    have hll_slice : limbLenNat (resVal * baseVal) ≤ sliceNat :=
      Nat.le_trans hll_rb_le (Nat.le_of_succ_le hslice_ge)
    apply l2c_bn_copy_call_wp Γ hCopy (dstXs := sResL) (srcXs := sProd1)
      (by rw [hll_rb_to, hsResL]; exact hll_slice)
      (by rw [hll_rb_to, hsProd1_len, hsProdL]; exact Nat.le_trans hll_slice hprod_ge)
      (by framecalc using hmL1)
    intro m1 hm1
    let sRes1 := sProd1.take (BitVec.ofNat 64 (limbLenNat (resVal * baseVal))).toNat ++
      sResL.drop (BitVec.ofNat 64 (limbLenNat (resVal * baseVal))).toNat
    have hsRes1_len : sRes1.length = sliceNat := by
      dsimp [sRes1]
      rw [List.length_append, List.length_take_of_le
          (by rw [hsProd1_len, hsProdL, hll_rb_to]; exact Nat.le_trans hll_slice hprod_ge),
        List.length_drop, hsResL, hll_rb_to, Nat.add_sub_of_le hll_slice]
    rw [wp_jump]; refine hJ1 (resVal * baseVal) sRes1 sProd1 m1
      (Nat.mul_pos hres_pos hbase_pos) ?_ hll_rb_le hsRes1_len (hsProd1_len.trans hsProdL)
      (limbsVal_take_append_prefix hll_rb_to (hsProd1_len ▸ hprod1_le) hprod1_val)
      (by framecalc using hm1)
    rw [show expBV.toNat = 2 * (expBV.toNat / 2) + 1 by omega, Nat.pow_succ] at heq
    rw [← heq]; ac_rfl
  · have he : (expBV &&& 1#64) = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one expBV.toNat with h0 | h1
      · exact h0
      · exact absurd h1 hodd)
    refine l2c_wp_jnz_false Γ (show (expBV &&& 1#64 != 0#64) = false by rw [he]; rfl) ?_
    rw [wp_jump, hrn_eq]
    refine hJ1 resVal sResL sProdL mL hres_pos ?_ hrn_le hsResL hsProdL hresVal hmL
    rw [show 2 * (expBV.toNat / 2) = expBV.toNat by omega]; exact heq

private theorem bn_nat_pow_sq_step {Γ : Env}
    (hMul : Γ.Has "bn_mul" bnMulSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {Q : Post [i64]} {X : XPost} (J2 : Cont [i64])
    (rt bufBase bufTmp bufProd bnBV : BitVec 64)
    (sliceNat prodLen nextExp tn resVal1 baseVal aVal bVal : Nat)
    (sBaseL sTmpL sProd1 : List (BitVec 64)) (R_sq : Mem 64 → Prop) (m1 : Mem 64)
    (hres1_pos : 0 < resVal1) (hbase_pos : 0 < baseVal)
    (heq1 : resVal1 * baseVal ^ (2 * nextExp) = aVal ^ bVal)
    (htn_ge : limbLenNat (aVal ^ bVal) ≤ tn)
    (hpow_lt : aVal ^ bVal < 2 ^ (64 * tn))
    (hbn_eq : bnBV = BitVec.ofNat 64 (limbLenNat baseVal))
    (hbn_le : limbLenNat baseVal ≤ tn)
    (hslice_ge : tn + 1 ≤ sliceNat) (hslice_lt : sliceNat < 2 ^ 64)
    (hprod_ge : sliceNat ≤ prodLen) (_hprod_lt : prodLen < 2 ^ 64)
    (hnext_lt_64 : nextExp < 2 ^ 64)
    (hsBaseL : sBaseL.length = sliceNat) (hsTmpL : sTmpL.length = sliceNat)
    (hsProd1 : sProd1.length = prodLen)
    (hbaseVal : limbsVal (sBaseL.take (limbLenNat baseVal)) = baseVal)
    (hm1 : (array64 bufBase sBaseL ⋆ array64 bufTmp sTmpL ⋆ array64 bufProd sProd1 ⋆ R_sq) m1)
    (hJ2 : ∀ (baseVal2 : Nat) (sBase2 sTmp2 sProd2 : List (BitVec 64)) (m2 : Mem 64),
      0 < baseVal2 → resVal1 * baseVal2 ^ nextExp = aVal ^ bVal →
      limbLenNat baseVal2 ≤ tn → sBase2.length = sliceNat → sTmp2.length = sliceNat →
      sProd2.length = prodLen → limbsVal (sBase2.take (limbLenNat baseVal2)) = baseVal2 →
      (array64 bufBase sBase2 ⋆ array64 bufTmp sTmp2 ⋆ array64 bufProd sProd2 ⋆ R_sq) m2 →
      J2 (BitVec.ofNat 64 (limbLenNat baseVal2), ()) m2) :
    wp Γ Q X
      (bnNatPowSqExpr rt (BitVec.ofNat 64 sliceNat) bufBase bufTmp bufProd bnBV
        (BitVec.ofNat 64 nextExp) (J2, ())) m1 := by
  unfold bnNatPowSqExpr
  have htn_lt64 : tn < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_succ_le hslice_ge) hslice_lt
  by_cases hnext0 : nextExp = 0
  · c0_hstraight
    refine l2c_wp_jnz_false Γ (by rw [hnext0]; rfl) ?_
    rw [wp_jump, hbn_eq]
    exact hJ2 baseVal sBaseL sTmpL sProd1 m1 hbase_pos (by simpa [hnext0] using heq1)
      hbn_le hsBaseL hsTmpL hsProd1 hbaseVal hm1
  · have hnext_pos : 0 < nextExp := Nat.pos_of_ne_zero hnext0
    have hbb_le_pow : baseVal * baseVal ≤ aVal ^ bVal := by
      have h1 : baseVal * baseVal ≤ baseVal ^ (2 * nextExp) := by
        simpa [Nat.pow_two] using
          Nat.pow_le_pow_right hbase_pos (Nat.mul_le_mul_left 2 hnext_pos)
      exact Nat.le_trans h1
        (Nat.le_trans (Nat.le_mul_of_pos_left _ hres1_pos) (Nat.le_of_eq heq1))
    have hbnbn_le : limbLenNat baseVal + limbLenNat baseVal ≤ sliceNat :=
      Nat.le_trans
        (limbLenNat_add_le_of_mul_lt hbase_pos hbase_pos (Nat.lt_of_le_of_lt hbb_le_pow hpow_lt))
        hslice_ge
    have hbnbn_lt64 : limbLenNat baseVal + limbLenNat baseVal < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hbnbn_le hslice_lt
    have hbn_to : bnBV.toNat = limbLenNat baseVal := by
      rw [hbn_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hbn_le htn_lt64)]
    have hbn_slice : bnBV.toNat ≤ sliceNat :=
      hbn_to ▸ Nat.le_trans hbn_le (Nat.le_of_succ_le hslice_ge)
    c0_hstraight
    refine l2c_wp_jnz_true Γ (bv64_ult_ofNat_true (by decide) hnext_lt_64 hnext_pos) ?_
    c0_hstraight
    have hbn_add : bnBV + bnBV = BitVec.ofNat 64 (limbLenNat baseVal + limbLenNat baseVal) :=
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, hbn_to, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbnbn_lt64])
    refine l2c_wp_jnz_false Γ (by
      rw [hbn_add]; exact bv64_ult_ofNat_false hslice_lt hbnbn_lt64 hbnbn_le) ?_
    apply l2c_bn_copy_call_wp Γ hCopy (dstXs := sTmpL) (srcXs := sBaseL)
      (hsTmpL ▸ hbn_slice) (hsBaseL ▸ hbn_slice) (by framecalc using hm1)
    intro m1a hm1a
    let sTmp2 := sBaseL.take bnBV.toNat ++ sTmpL.drop bnBV.toNat
    have hsTmp2_len : sTmp2.length = sliceNat := by
      dsimp [sTmp2]
      rw [List.length_append, List.length_take_of_le (hsBaseL ▸ hbn_slice),
        List.length_drop, hsTmpL, Nat.add_sub_of_le hbn_slice]
    have hsTmp2_val : limbsVal (sTmp2.take (limbLenNat baseVal)) = baseVal :=
      limbsVal_take_append_prefix hbn_to (hsBaseL ▸ hbn_to ▸ hbn_slice) hbaseVal
    apply bn_mul_call_wp Γ hMul (aXs := sBaseL) (bXs := sTmp2) (outXs := sProd1)
      (hsBaseL ▸ hbn_slice) (hsTmp2_len ▸ hbn_slice)
      (by rw [hbn_to, hsProd1]; exact Nat.le_trans hbnbn_le hprod_ge)
      (by rw [hbn_to]; exact hbnbn_lt64)
      (by framecalc using hm1a)
    intro sProd2 m1b hsProd2_len hprod2_le hprod2_val hm1b
    rw [hbn_to, hbaseVal, hsTmp2_val] at hprod2_le hprod2_val ⊢; dsimp only
    have hll_bb_le : limbLenNat (baseVal * baseVal) ≤ tn :=
      Nat.le_trans (limbLenNat_mono hbb_le_pow) htn_ge
    have hll_bb_to : (BitVec.ofNat 64 (limbLenNat (baseVal * baseVal))).toNat =
        limbLenNat (baseVal * baseVal) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hll_bb_le htn_lt64)]
    have hll_slice : (BitVec.ofNat 64 (limbLenNat (baseVal * baseVal))).toNat ≤ sliceNat := by
      rw [hll_bb_to]; exact Nat.le_trans hll_bb_le (Nat.le_of_succ_le hslice_ge)
    apply l2c_bn_copy_call_wp Γ hCopy (dstXs := sBaseL) (srcXs := sProd2)
      (hsBaseL ▸ hll_slice) (by rw [hsProd2_len, hsProd1]; exact Nat.le_trans hll_slice hprod_ge)
      (by framecalc using hm1b)
    intro m2 hm2
    let sBase2 := sProd2.take (BitVec.ofNat 64 (limbLenNat (baseVal * baseVal))).toNat ++
      sBaseL.drop (BitVec.ofNat 64 (limbLenNat (baseVal * baseVal))).toNat
    have hsBase2_len : sBase2.length = sliceNat := by
      dsimp [sBase2]
      rw [List.length_append, List.length_take_of_le
          (by rw [hsProd2_len, hsProd1]; exact Nat.le_trans hll_slice hprod_ge),
        List.length_drop, hsBaseL, Nat.add_sub_of_le hll_slice]
    have hsBase2_val : limbsVal (sBase2.take (limbLenNat (baseVal * baseVal))) =
        baseVal * baseVal :=
      limbsVal_take_append_prefix hll_bb_to (hsProd2_len ▸ hprod2_le) hprod2_val
    rw [wp_jump]
    refine hJ2 (baseVal * baseVal) sBase2 sTmp2 sProd2 m2 (Nat.mul_pos hbase_pos hbase_pos) ?_
      hll_bb_le hsBase2_len hsTmp2_len (hsProd2_len.trans hsProd1) hsBase2_val
      (by framecalc using hm2)
    rw [← Nat.pow_two, ← Nat.pow_mul, ← heq1]

/-- Extracted scratch-partition + binary-exponentiation loop WP for `bn_nat_pow`. -/
private theorem bn_nat_pow_main_wp {Γ : Env}
    (hLoad : Γ.Has "bn_load_nat" bnLoadNatSpec) (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    {rt a scr : BitVec 64} {st : RtC0State} {scrLimbs : List (BitVec 64)} {objs : List LcnfObj}
    {aVal bVal : Nat} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {Jpanic : Tup Cont [[]]}
    (hwf : BigNumRtWf rt st scr scrLimbs) (hna : natRep a aVal objs)
    (ha_pos : 0 < aVal) (hb0 : bVal ≠ 0) (hb63 : bVal < 2 ^ 63)
    (htn_max : limbLenNat (aVal ^ bVal) ≤ mpzMaxLimbs)
    (hscr_cap : 4 * (limbLenNat (aVal ^ bVal) + 1) ≤ scrLimbs.length)
    (halloc : 2 ^ 63 ≤ aVal ^ bVal → canAllocBytes st (16 + 8 * limbLenNat (aVal ^ bVal)))
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hpost : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natRep res (aVal ^ bVal) objs' → (∀ o ∈ objs, o ∈ objs') →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X
      (bnNatPowMainExpr rt a (BitVec.ofNat 64 bVal) (BitVec.ofNat 64 (limbLenNat aVal))
        (BitVec.ofNat 64 scrLimbs.length) scr Jpanic) m := by
  have h48 := hwf.1; have hscr0 := hwf.2.2.1; have hlen64 := hwf.2.2.2.2.1
  let na := limbLenNat aVal; let tn := limbLenNat (aVal ^ bVal)
  have htn_pos : 1 ≤ tn := limbLenNat_pos_iff.mpr (Nat.pow_pos ha_pos)
  have hna_le_tn : na ≤ tn := limbLenNat_mono (Nat.le_self_pow hb0 aVal)
  have hna_max : na ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep hna
  unfold bnNatPowMainExpr bigNumRtInv at *
  c0_hstraight
  refine l2c_wp_jnz_false Γ (by simp [hscr0]) ?_; c0_hstraight
  refine l2c_wp_jnz_false Γ (bv64_ult_ofNat_false hlen64 (by decide)
    (Nat.le_trans (Nat.le_mul_of_pos_right 4 (Nat.succ_pos _)) hscr_cap)) ?_
  refine wp_udiv_of (show (4#64 : BitVec 64) ≠ 0#64 by decide) ?_
  dsimp only [Arg.val]
  let sliceNat := scrLimbs.length / 4
  have hslice_ge : tn + 1 ≤ sliceNat :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_comm 4 _ ▸ hscr_cap)
  have hslice_lt : sliceNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlen64
  have hprod_ge : sliceNat ≤ scrLimbs.length - 3 * sliceNat := by dsimp [sliceNat]; omega
  have hprod_lt : scrLimbs.length - 3 * sliceNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlen64
  rw [show (BitVec.ofNat 64 scrLimbs.length / 4) = BitVec.ofNat 64 sliceNat from
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hlen64,
        Nat.mod_eq_of_lt hslice_lt])]
  c0_hstraight
  refine l2c_wp_jnz_false Γ (bv64_ult_ofNat_false hslice_lt
    (Nat.lt_of_le_of_lt hna_max (by decide))
    (Nat.le_trans hna_le_tn (Nat.le_of_succ_le hslice_ge))) ?_; c0_hstraight
  let bufRes := scr; let bufBase := scr + 8#64 * BitVec.ofNat 64 sliceNat
  let bufTmp := scr + 16#64 * BitVec.ofNat 64 sliceNat
  let bufProd := scr + 24#64 * BitVec.ofNat 64 sliceNat
  have hbufBase : bufBase = scr + BitVec.ofNat 64 (8 * sliceNat) :=
    (bv64_mul_off_eq scr 8 sliceNat 1 hslice_lt rfl).trans (by simp)
  have hbufTmp : bufTmp = scr + BitVec.ofNat 64 (8 * (sliceNat + sliceNat)) :=
    (bv64_mul_off_eq scr 16 sliceNat 2 hslice_lt rfl).trans
      (by simp [show 2 * sliceNat = sliceNat + sliceNat by omega])
  have hbufProd : bufProd = scr + BitVec.ofNat 64 (8 * (sliceNat + sliceNat + sliceNat)) :=
    (bv64_mul_off_eq scr 24 sliceNat 3 hslice_lt rfl).trans
      (by simp [show 3 * sliceNat = sliceNat + sliceNat + sliceNat by omega])
  have hsplit4 := array64_split4 scr scrLimbs sliceNat sliceNat sliceNat
    (by dsimp [sliceNat]; omega)
  let sRes0 := scrLimbs.take sliceNat
  let sBase0 := (scrLimbs.drop sliceNat).take sliceNat
  let sTmp0 := (scrLimbs.drop (sliceNat + sliceNat)).take sliceNat
  let sProd0 := scrLimbs.drop (sliceNat + sliceNat + sliceNat)
  have hsRes0_len : sRes0.length = sliceNat := List.length_take_of_le (Nat.div_le_self _ _)
  have hsBase0_len : sBase0.length = sliceNat := by
    dsimp [sBase0, sliceNat]; rw [List.length_take, List.length_drop]; omega
  have hsTmp0_len : sTmp0.length = sliceNat := by
    dsimp [sTmp0, sliceNat]; rw [List.length_take, List.length_drop]; omega
  have hsProd0_len : sProd0.length = scrLimbs.length - 3 * sliceNat := by
    dsimp [sProd0]; rw [List.length_drop]; omega
  let R_loop : Mem 64 → Prop :=
    rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ lcnfHeap objs ⋆ R
  have hm_st : (array64 bufRes sRes0 ⋆ (array64 bufBase sBase0 ⋆ array64 bufTmp sTmp0 ⋆
      array64 bufProd sProd0 ⋆ R_loop)) m := by
    rw [hsplit4] at hm; rw [hbufBase, hbufTmp, hbufProd]
    dsimp only [R_loop, bufRes, sRes0, sBase0, sTmp0, sProd0]
    simp only [Nat.add_assoc] at hm ⊢; framecalc using hm
  have h0_lt_slice : 0 < sliceNat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one htn_pos) (Nat.le_of_succ_le hslice_ge)
  refine wp_store_array64 (xs := sRes0) (i := 0) (v := Arg.imm 1#64) (base := bufRes)
    rfl (hsRes0_len ▸ h0_lt_slice) hm_st ?_
  intro m1 hm1
  let sRes1 := sRes0.set 0 1#64
  have hsRes1_len : sRes1.length = sliceNat := by simp [sRes1, hsRes0_len]
  have hsRes1_val : limbsVal (sRes1.take 1) = 1 :=
    limbsVal_take_one_set0 (hsRes0_len ▸ h0_lt_slice)
  have hm1_load : (lcnfHeap objs ⋆ array64 bufBase sBase0 ⋆ (array64 bufRes sRes1 ⋆
      array64 bufTmp sTmp0 ⋆ array64 bufProd sProd0 ⋆ (rtC0Inv rt st ⋆
      cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R))) m1 := by
    dsimp only [Arg.val, R_loop] at hm1; dsimp only [sRes1]; framecalc using hm1
  apply bn_load_nat_call_wp Γ hLoad hna
    (hsBase0_len ▸ Nat.le_trans hna_le_tn (Nat.le_of_succ_le hslice_ge)) hm1_load
  intro sBase1 m2 hsBase1_len hsBase1_val _ hm2
  let PowInv : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun ys mL =>
    match ys with
    | (expBV, rnBV, bnBV, ()) => ∃ resVal baseVal sResL sBaseL sTmpL sProdL,
      0 < resVal ∧ 0 < baseVal ∧ resVal * baseVal ^ expBV.toNat = aVal ^ bVal ∧
      rnBV = BitVec.ofNat 64 (limbLenNat resVal) ∧
      bnBV = BitVec.ofNat 64 (limbLenNat baseVal) ∧
      limbLenNat resVal ≤ tn ∧ limbLenNat baseVal ≤ tn ∧ sResL.length = sliceNat ∧
      sBaseL.length = sliceNat ∧ sTmpL.length = sliceNat ∧
      sProdL.length = scrLimbs.length - 3 * sliceNat ∧
      limbsVal (sResL.take (limbLenNat resVal)) = resVal ∧
      limbsVal (sBaseL.take (limbLenNat baseVal)) = baseVal ∧
      (array64 bufRes sResL ⋆ array64 bufBase sBaseL ⋆ array64 bufTmp sTmpL ⋆
       array64 bufProd sProdL ⋆ R_loop) mL
  let μ : Tup Val [i64, i64, i64] → Mem 64 → Nat := fun ys _ => ys.1.toNat
  apply wp_loop_inv PowInv μ
  · intro J hJ; rw [wp_jump]; apply hJ
    refine ⟨1, aVal, sRes1, sBase1, sTmp0, sProd0, Nat.one_pos, ha_pos, ?_, ?_, rfl, ?_,
      hna_le_tn, hsRes1_len, hsBase1_len.trans hsBase0_len, hsTmp0_len, hsProd0_len, ?_,
      hsBase1_val, ?_⟩
    · rw [Arg.val_var, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hb63 (by decide)), Nat.one_mul]
    · simp [limbLenNat_eq_one]
    · simpa [limbLenNat_eq_one] using htn_pos
    · simpa [limbLenNat_eq_one] using hsRes1_val
    · dsimp [R_loop]; framecalc using hm2
  · rintro J ⟨expBV, rnBV, bnBV, ⟨⟩⟩ mL ⟨resVal, baseVal, sResL, sBaseL, sTmpL, sProdL,
      hres_pos, hbase_pos, heq, hrn_eq, hbn_eq, hrn_le, hbn_le, hsResL, hsBaseL, hsTmpL,
      hsProdL, hresVal, hbaseVal, hmL⟩ hrec
    dsimp only; c0_hstraight; dsimp only
    by_cases hexp0 : expBV.toNat = 0
    · refine l2c_wp_jnz_false Γ (by rw [BitVec.ult]; simp [hexp0]) ?_
      have hres_final : resVal = aVal ^ bVal := by
        rw [hexp0, Nat.pow_zero, Nat.mul_one] at heq; exact heq
      have hrn_tn : limbLenNat resVal = tn := congrArg limbLenNat hres_final
      have hrn_toNat : rnBV.toNat = tn := by
        rw [hrn_eq, hrn_tn, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_succ_le hslice_ge) hslice_lt)]
      have hval_take : limbsVal (sResL.take rnBV.toNat) = aVal ^ bVal := by
        rw [hrn_toNat, ← hrn_tn, ← hres_final]; exact hresVal
      have hm_from : (rtC0Inv rt st ⋆ array64 bufRes sResL ⋆ lcnfHeap objs ⋆
          (array64 bufBase sBaseL ⋆ array64 bufTmp sTmpL ⋆ array64 bufProd sProdL ⋆
          cell64 (rt + 33672#64) scr ⋆
          cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R)) mL := by
        dsimp [R_loop] at hmL; framecalc using hmL
      apply bn_nat_from_limbs_call_wp Γ hFrom
        (by rw [hrn_toNat, hsResL]; exact Nat.le_of_succ_le hslice_ge)
        (hrn_toNat ▸ htn_max) h48 (fun hge => by
          have htl := limbLenNat_trimLenLoop (xs := sResL) (n := rnBV.toNat)
            (by rw [hrn_toNat, hsResL]; exact Nat.le_of_succ_le hslice_ge)
          rw [hval_take] at htl hge; change _ ∨ _; rw [← htl]; exact halloc hge) hm_from
      intro res st' objs' m' hmeta hrem hb' hnat_res hsmall hbig hm'
      rw [wp_ret]; rw [hval_take] at hnat_res hsmall hbig
      let scrLimbs' := sResL ++ sBaseL ++ sTmpL ++ sProdL
      have hlen_scr' : scrLimbs'.length = scrLimbs.length := by
        dsimp [scrLimbs']; simp only [List.length_append, hsResL, hsBaseL, hsTmpL, hsProdL]
        dsimp [sliceNat]; omega
      have hjoin := array64_join4 scr sResL sBaseL sTmpL sProdL sliceNat sliceNat sliceNat
        hsResL hsBaseL hsTmpL
      have hm'_fin : (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' := by
        unfold bigNumRtInv; rw [← hjoin, ← hbufBase, ← hbufTmp, ← hbufProd, hlen_scr']
        framecalc using hm'
      exact hpost res st' scrLimbs' objs' m' hmeta hrem
        (BigNumRtWf.with_state_len hwf hb' hlen_scr')
        hnat_res (objs_mem_of_from_limbs hsmall hbig) hm'_fin
    · have hexp_pos : 0 < expBV.toNat := Nat.pos_of_ne_zero hexp0
      refine l2c_wp_jnz_true Γ (by rw [BitVec.ult]; simp [hexp_pos]) ?_
      let PowMid1 : Tup Val [i64] → Mem 64 → Prop := fun ys1 m1 =>
        ∃ resVal1 sRes1 sProd1, 0 < resVal1 ∧
          resVal1 * baseVal ^ (2 * (expBV.toNat / 2)) = aVal ^ bVal ∧
          ys1.1 = BitVec.ofNat 64 (limbLenNat resVal1) ∧ limbLenNat resVal1 ≤ tn ∧
          sRes1.length = sliceNat ∧ sProd1.length = scrLimbs.length - 3 * sliceNat ∧
          limbsVal (sRes1.take (limbLenNat resVal1)) = resVal1 ∧
          (array64 bufRes sRes1 ⋆ array64 bufBase sBaseL ⋆ array64 bufTmp sTmpL ⋆
           array64 bufProd sProd1 ⋆ R_loop) m1
      apply wp_join_group PowMid1
      · rintro _ ⟨rn1BV, ⟨⟩⟩ m1 ⟨resVal1, sRes1, sProd1, hres1_pos, heq1, hrn1_eq,
          hrn1_le, hsRes1, hsProd1, hres1Val, hm1⟩
        c0_hstraight
        let nextExp := expBV.toNat / 2
        have hnext_lt64 : nextExp < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) expBV.isLt
        have hnext_eq : expBV >>> 1 = BitVec.ofNat 64 nextExp := BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hnext_lt64])
        rw [hnext_eq]
        let PowMid2 : Tup Val [i64] → Mem 64 → Prop := fun ys2 m2 =>
          ∃ baseVal2 sBase2 sTmp2 sProd2, 0 < baseVal2 ∧
            resVal1 * baseVal2 ^ nextExp = aVal ^ bVal ∧
            ys2.1 = BitVec.ofNat 64 (limbLenNat baseVal2) ∧ limbLenNat baseVal2 ≤ tn ∧
            sBase2.length = sliceNat ∧ sTmp2.length = sliceNat ∧
            sProd2.length = scrLimbs.length - 3 * sliceNat ∧
            limbsVal (sBase2.take (limbLenNat baseVal2)) = baseVal2 ∧
            (array64 bufRes sRes1 ⋆ array64 bufBase sBase2 ⋆ array64 bufTmp sTmp2 ⋆
             array64 bufProd sProd2 ⋆ R_loop) m2
        apply wp_join_group PowMid2
        · rintro _ ⟨bn2BV, ⟨⟩⟩ m2 ⟨baseVal2, sBase2, sTmp2, sProd2, hbase2_pos, heq2,
            hbn2_eq, hbn2_le, hsBase2, hsTmp2, hsProd2, hbase2Val, hm2⟩
          dsimp only [Blocks.get_here]; rw [wp_jump]; apply hrec
          · dsimp only [μ, vals, Arg.val]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnext_lt64]
            exact Nat.div_lt_self hexp_pos (by decide)
          · refine ⟨resVal1, baseVal2, sRes1, sBase2, sTmp2, sProd2, hres1_pos, hbase2_pos,
              ?_, hrn1_eq, hbn2_eq, hrn1_le, hbn2_le, hsRes1, hsBase2, hsTmp2, hsProd2,
              hres1Val, hbase2Val, hm2⟩
            dsimp only [Arg.val]
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnext_lt64]
        · intro J2 hJ2
          exact bn_nat_pow_sq_step hMul hCopy J2 rt bufBase bufTmp bufProd bnBV sliceNat
            (scrLimbs.length - 3 * sliceNat) nextExp tn resVal1 baseVal aVal bVal sBaseL
            sTmpL sProd1 (array64 bufRes sRes1 ⋆ R_loop) m1 hres1_pos hbase_pos heq1
            (Nat.le_refl _) limbLenNat_lt_pow hbn_eq hbn_le hslice_ge hslice_lt
            hprod_ge hprod_lt hnext_lt64 hsBaseL hsTmpL hsProd1 hbaseVal (by framecalc using hm1)
            (fun bv2 sb2 st2 sp2 m2 hp2 he2 hle2 hsb2 hst2 hsp2 hv2 hm2 =>
              hJ2 (BitVec.ofNat 64 (limbLenNat bv2), ()) m2
                ⟨bv2, sb2, st2, sp2, hp2, he2, rfl, hle2, hsb2, hst2, hsp2, hv2,
                  by framecalc using hm2⟩)
      · intro J1 hJ1
        exact bn_nat_pow_mul_step hMul hCopy J1 rt bufRes bufBase bufProd expBV rnBV bnBV
          sliceNat (scrLimbs.length - 3 * sliceNat) tn resVal baseVal aVal bVal sResL
          sBaseL sProdL (array64 bufTmp sTmpL ⋆ R_loop) mL hres_pos hbase_pos heq
          (Nat.le_refl _) hexp_pos
          hrn_eq hbn_eq hrn_le hbn_le limbLenNat_lt_pow hslice_ge hslice_lt
          hprod_ge hprod_lt hsResL hsBaseL hsProdL hresVal hbaseVal
          (by framecalc using hmL) (fun rv1 sr1 sp1 m1 hp1 he1 hle1 hsr1 hsp1 hv1 hm1 =>
            hJ1 (BitVec.ofNat 64 (limbLenNat rv1), ()) m1
              ⟨rv1, sr1, sp1, hp1, he1, rfl, hle1, hsr1, hsp1, hv1,
                by framecalc using hm1⟩)

public theorem bn_nat_pow_wp (Γ : Env)
    (hLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hLoad : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (xs : Tup Val [i64, i64, i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (hspec : bnNatPowSpec xs m Q X) :
    Func.wp Γ bn_nat_pow.body xs m Q X := by
  rcases xs with ⟨rt, a, b, ⟨⟩⟩
  rcases hspec with ⟨st, scr, scrLimbs, objs, aVal, bVal, R, hwf, hna, hnb, hpow, hm, hpost⟩
  unfold Func.wp bn_nat_pow bn_nat_pow_body; dsimp only; c0_hstraight
  by_cases hb0 : bVal = 0
  · refine l2c_wp_jnz_true Γ (by simp [(bv64_eq_one_iff_natRep_zero hnb).mpr hb0]) ?_
    rw [wp_ret]
    exact hpost 3#64 st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _)
      hwf (by simp [hb0, Nat.pow_zero, natRep]) (fun o ho _ => ho) (fun o ho _ => ho) hm
  · have hbne : b ≠ 1#64 := fun h => hb0 ((bv64_eq_one_iff_natRep_zero hnb).mp h)
    refine l2c_wp_jnz_false Γ (by simp [hbne]) ?_; c0_hstraight
    by_cases ha0 : aVal = 0
    · refine l2c_wp_jnz_true Γ (by simp [(bv64_eq_one_iff_natRep_zero hna).mpr ha0]) ?_
      rw [wp_ret]
      exact hpost 1#64 st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _)
        hwf (by simp [ha0, Nat.zero_pow (Nat.pos_of_ne_zero hb0), natRep])
        (fun o ho _ => ho) (fun o ho _ => ho) hm
    · have hane1 : a ≠ 1#64 := fun h => ha0 ((bv64_eq_one_iff_natRep_zero hna).mp h)
      refine l2c_wp_jnz_false Γ (by simp [hane1]) ?_; c0_hstraight
      by_cases ha1 : aVal = 1
      · refine l2c_wp_jnz_true Γ (by simp [(bv64_eq_three_iff_natRep_one hna).mpr ha1]) ?_
        rw [wp_ret]
        exact hpost 3#64 st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _)
          hwf (by simp [ha1, Nat.one_pow, natRep]) (fun o ho _ => ho) (fun o ho _ => ho) hm
      · have hane3 : a ≠ 3#64 := fun h => ha1 ((bv64_eq_three_iff_natRep_one hna).mp h)
        rcases hpow with rfl | rfl | rfl | ⟨hb63, htn_max, hscr_cap, halloc⟩
        · exact absurd rfl hb0
        · exact absurd rfl ha0
        · exact absurd rfl ha1
        · have hna_max : limbLenNat aVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep hna
          rcases natRep_small_bits hnb hb63 with ⟨hb1, hbshift⟩
          refine l2c_wp_jnz_false Γ (by simp [hane3]) ?_; c0_hstraight
          refine l2c_wp_jnz_false Γ (by simp [hb1]) ?_; c0_hstraight
          apply bn_nat_len_call_wp Γ hLen hna (by unfold bigNumRtInv at hm; framecalc using hm)
          rw [hbshift]; dsimp only; c0_hstraight
          refine l2c_wp_jnz_false Γ (bv64_ult_ofNat_false (by decide)
            (Nat.lt_of_le_of_lt hna_max (by decide)) hna_max) ?_
          c0_hstraight
          have hm_cap : (cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
              (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆ array64 scr scrLimbs ⋆
                lcnfHeap objs ⋆ R)) m := by unfold bigNumRtInv at hm; framecalc using hm
          rw [wp_load]; refine ⟨BitVec.ofNat 64 scrLimbs.length, loadVal_cell64 hm_cap, ?_⟩
          c0_hstraight
          have hm_scr : (cell64 (rt + 33672#64) scr ⋆ (rtC0Inv rt st ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrLimbs ⋆
              lcnfHeap objs ⋆ R)) m := by unfold bigNumRtInv at hm; framecalc using hm
          rw [wp_load]; refine ⟨scr, loadVal_cell64 hm_scr, ?_⟩
          refine wp_join_group (fun _ _ => False) (by rintro J _ _ hF; exact hF.elim) ?_
          intro Jpanic _
          exact bn_nat_pow_main_wp (Jpanic := (Jpanic, ())) hLoad hMul hCopy hFrom hwf hna
            (Nat.pos_of_ne_zero ha0) hb0 hb63 htn_max hscr_cap halloc hm
            fun res st' scrLimbs' objs' m' hmeta hrem hwf' hrep hmem hm' =>
              hpost res st' scrLimbs' objs' m' hmeta hrem hwf' hrep
                (fun o ho _ => hmem o ho) (fun o ho _ => hmem o ho) hm'

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
