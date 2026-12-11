/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Dsl
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack
import LeanQbe.T.Examples.Cpc.Rare.Lib.BvRareKit
import Init.Data.BitVec.Lemmas
import Init.Omega

/-!
# BitVec RARE Rewrite Library: Extract, Concat, Extend & Extend-vs-Const (`BvExtract`)

30 kernel-verified (`<= std3`, width-polymorphic) BitVec RARE rewrite rules covering:
- Whole, nested, and complemented extractions (`bv_extract_whole`, `bv_extract_extract`,
  `bv_extract_not`, 3 rules),
- Extract-over-concat & concat-extract-merge (`bv_extract_concat_{1..4}`,
  `bv_concat_extract_merge`, 5 rules),
- Equality-of-extract splitting (`bv_eq_extract_elim{1,2,3}`, 3 rules),
- `zero_extend`/`sign_extend` eliminations, merging, and extract-over-sign-extend
  (`bv_{zero,sign}_extend_eliminate*`, `bv_merge_*_extend*`, `bv_extract_sign_extend_{1..3}`,
  9 rules),
- Extend-vs-constant equality and `bvult` rules (`bv_{zero,sign}_extend_{eq,ult}_const_*`,
  10 rules).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.BvExtract

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvRareKit

private theorem bvextract_whole_of_eq {R : Type} {U D : Nat → Type} {hi w : Nat}
    (hw : 0 < w) (heq : hi + 1 = w) (x : BitVec w) :
    (⟨.bv (hi - 0 + 1), Ops.Bv.bvextract hi 0 x⟩ : DynVal R U D) = ⟨.bv w, x⟩ := by
  obtain rfl : hi = w - 1 := by omega
  exact bvextract_whole_dyn hw x

private theorem bv_eq_extract_split_high_of_eq {hi lo w : Nat}
    (hlo : 0 < lo) (hloLt : lo < w) (heq : hi + 1 = w)
    (x : BitVec w) (y : BitVec (hi - lo + 1)) :
    (Ops.Bv.bvextract hi lo x = y) ↔
      x = (Ops.Bv.bvconcat y (Ops.Bv.bvextract (lo - 1) 0 x)).cast (by omega) := by
  obtain rfl : hi = w - 1 := by omega
  exact bv_eq_extract_split_high hlo hloLt x y

private theorem bvCmpCastSem_ult_left {w1 w2 : Nat} (hw : w1 = w2)
    (a : BitVec w1) (b : BitVec w2) :
    bvCmpCastSem .bvult a b ↔ Ops.Bv.bvult (a.cast hw) b := by
  subst hw; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

private theorem toNat_lt_pow2 {p wm : Nat} {c : BitVec wm} (hp : p < wm)
    (h : Ops.Bv.bvult c (BitVec.ofNat wm (2 ^ p))) : c.toNat < 2 ^ p := by
  have h1 := (Ops.Bv.bvult_iff ..).mp h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hp)] at h1

private theorem toNat_le_pow2 {p wm : Nat} {c : BitVec wm} (hp : p < wm)
    (h : Ops.Bv.bvule c (BitVec.ofNat wm (2 ^ p))) : c.toNat ≤ 2 ^ p := by
  have h1 := (Ops.Bv.bvule_iff ..).mp h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hp)] at h1

private theorem pow2_le_toNat {p wm : Nat} {c : BitVec wm} (hp : p < wm)
    (h : Ops.Bv.bvuge c (BitVec.ofNat wm (2 ^ p))) : 2 ^ p ≤ c.toNat := by
  have h1 := (Ops.Bv.bvuge_iff ..).mp h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hp)] at h1

private theorem negpow2_le_toNat {p wm : Nat} {c : BitVec wm} (hp : p < wm)
    (h : Ops.Bv.bvuge c (Ops.Bv.bvneg (BitVec.ofNat wm (2 ^ p)))) : 2 ^ wm - 2 ^ p ≤ c.toNat := by
  have h1 := (Ops.Bv.bvuge_iff ..).mp h
  rwa [bvneg_pow2_toNat hp] at h1

private theorem toNat_lt_negpow2 {p wm : Nat} {c : BitVec wm} (hp : p < wm)
    (h : Ops.Bv.bvult c (Ops.Bv.bvneg (BitVec.ofNat wm (2 ^ p)))) : c.toNat < 2 ^ wm - 2 ^ p := by
  have h1 := (Ops.Bv.bvult_iff ..).mp h
  rwa [bvneg_pow2_toNat hp] at h1

private theorem toNat_le_negpow2 {p wm : Nat} {c : BitVec wm} (hp : p < wm)
    (h : Ops.Bv.bvule c (Ops.Bv.bvneg (BitVec.ofNat wm (2 ^ p)))) : c.toNat ≤ 2 ^ wm - 2 ^ p := by
  have h1 := (Ops.Bv.bvule_iff ..).mp h
  rwa [bvneg_pow2_toNat hp] at h1

private theorem notpow2_le_toNat {p wm : Nat} {c : BitVec wm} (hp : p < wm)
    (h : Ops.Bv.bvuge c (Ops.Bv.bvnot (BitVec.ofNat wm (2 ^ p)))) :
    2 ^ wm - 1 - 2 ^ p ≤ c.toNat := by
  have h1 := (Ops.Bv.bvuge_iff ..).mp h
  rwa [bvnot_pow2_toNat hp] at h1

private theorem subpow2_le_toNat {p wm : Nat} {c : BitVec wm} (hp : p < wm)
    (h : Ops.Bv.bvuge c (Ops.Bv.bvsub (BitVec.ofNat wm (2 ^ p)) (BitVec.ofNat wm 1))) :
    2 ^ p - 1 ≤ c.toNat := by
  have h1 := (Ops.Bv.bvuge_iff ..).mp h
  rwa [bvsub_pow2_one_toNat hp] at h1

@[expose] public section

/-! ## 1. Core Extraction, Concatenation & Extract-Equality Rules (11 Rules) -/

kit_rewrite bv_extract_whole :
  pBvExtract (pnum 1) (pnumx (eLit 0)) (pvar 0) ↦ pvar 0
    with [gNumv 1 1, gWidth 0 0, gNumEq (eAdd (eReg 1) (eLit 1)) (eReg 0)]
  by kit_bv_prep; apply bvextract_whole_of_eq <;> omega

kit_rewrite bv_extract_extract :
  pBvExtract (pnum 1) (pnum 2) (pBvExtract (pnum 3) (pnum 4) (pvar 0)) ↦
    withNumv 1 1 (withNumv 2 2 (withNumv 4 4
      (pBvExtract (pnumx (eAdd (eReg 4) (eReg 1))) (pnumx (eAdd (eReg 4) (eReg 2))) (pvar 0))))
    with [gNumv 3 3, gNumLe (eReg 4) (eReg 3), gNumLe (eReg 2) (eReg 1),
      gNumLe (eAdd (eReg 4) (eReg 1)) (eReg 3)]
  by kit_bv_prep; apply bvextract_extract_dyn <;> omega

kit_rewrite bv_extract_not :
  pBvExtract (pnum 1) (pnum 2) (pBvNot (pvar 0)) ↦ pBvNot (pBvExtract (pvar 1) (pvar 2) (pvar 0))
    with [gNumv 1 1, gNumv 2 2, gWidth 0 0, gNumLe (eReg 2) (eReg 1), gNumLt (eReg 1) (eReg 0)]
  by kit_bv_prep; apply dynVal_eq_of_bv_eq; apply bvextract_not_eq <;> omega

kit_rewrite bv_extract_concat_1 :
  pBvExtract (pnum 2) (pnum 3) (pBvConcat (pvar 1) (pvar 0)) ↦
    pBvExtract (pvar 2) (pvar 3) (pvar 0)
    with [gNumv 2 2, gNumv 3 3, gWidth 0 0, gNumLe (eReg 3) (eReg 2), gNumLt (eReg 2) (eReg 0)]
  by kit_bv_prep; apply dynVal_eq_of_bv_eq; apply bvextract_concat_low <;> omega

kit_rewrite bv_extract_concat_2 :
  pBvExtract (pnum 2) (pnum 3) (pBvConcat (pvar 1) (pvar 0)) ↦
    withNumv 2 2 (withNumv 3 3 (withBvWidth 0 0 (pBvConcat
      (pBvExtract (pnumx (eSub (eReg 2) (eReg 0))) (pnumx (eLit 0)) (pvar 1))
      (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pvar 3) (pvar 0)))))
    with [gNumLt (eReg 3) (eReg 0), gNumLe (eReg 0) (eReg 2)]
  by kit_bv_prep; apply bvextract_concat_split <;> omega

kit_rewrite bv_extract_concat_3 :
  pBvExtract (pnum 2) (pnum 3) (pBvConcat (pvar 1) (pvar 0)) ↦
    withNumv 2 2 (withNumv 3 3 (withBvWidth 0 0
      (pBvExtract (pnumx (eSub (eReg 2) (eReg 0))) (pnumx (eSub (eReg 3) (eReg 0))) (pvar 1))))
    with [gNumLe (eReg 0) (eReg 3), gNumLe (eReg 3) (eReg 2)]
  by kit_bv_prep; apply bvextract_concat_high <;> omega

kit_rewrite bv_extract_concat_4 :
  pBvExtract (pnum 3) (pnum 4) (pBvConcat (pvar 2) (pBvConcat (pvar 1) (pvar 0))) ↦
    withNumv 3 3 (withNumv 4 4 (withBvWidth 0 0
      (pBvExtract (pnumx (eSub (eReg 3) (eReg 0))) (pnumx (eSub (eReg 4) (eReg 0))) (pvar 1))))
    with [gWidth 1 1, gNumLe (eReg 0) (eReg 4), gNumLe (eReg 4) (eReg 3),
      gNumLt (eReg 3) (eAdd (eReg 0) (eReg 1))]
  by
    kit_bv_prep
    rw [bvextract_concat_low (by omega) (by omega)]
    apply bvextract_concat_high <;> omega

kit_rewrite bv_concat_extract_merge :
  pBvConcat (pBvExtract (pnum 1) (pnum 2) (pvar 0)) (pBvExtract (pnum 3) (pnum 4) (pvar 0)) ↦
    pBvExtract (pvar 1) (pvar 4) (pvar 0)
    with [gNumv 1 1, gNumv 2 2, gNumv 3 3, gNumv 4 4,
      gNumLe (eReg 4) (eReg 3), gNumEq (eReg 2) (eAdd (eReg 3) (eLit 1)),
      gNumLe (eReg 2) (eReg 1)]
  by kit_bv_prep; apply bvconcat_extract_merge_dyn <;> omega

kit_rewrite bv_eq_extract_elim1 :
  pEq (pBvExtract (pnum 2) (pnum 3) (pvar 0)) (pvar 1) ↦
    withNumv 2 2 (withNumv 3 3 (withBvWidth 0 0 (pEq (pvar 0)
      (pBvConcat
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eAdd (eReg 2) (eLit 1))) (pvar 0))
        (pBvConcat (pvar 1)
          (pBvExtract (pnumx (eSub (eReg 3) (eLit 1))) (pnumx (eLit 0)) (pvar 0)))))))
    with [gNumLt (eLit 0) (eReg 3), gNumLe (eReg 3) (eReg 2),
      gNumLt (eAdd (eReg 2) (eLit 1)) (eReg 0)]
  by
    kit_bv_prep; rw [dyn_bv_eq_cast_iff (by omega)]
    apply dynVal_eq_of_bool_iff; apply bv_eq_extract_split_mid <;> omega

kit_rewrite bv_eq_extract_elim2 :
  pEq (pBvExtract (pnum 2) (pnumx (eLit 0)) (pvar 0)) (pvar 1) ↦
    withNumv 2 2 (withBvWidth 0 0 (pEq (pvar 0)
      (pBvConcat
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eAdd (eReg 2) (eLit 1))) (pvar 0))
        (pvar 1))))
    with [gNumLt (eAdd (eReg 2) (eLit 1)) (eReg 0)]
  by
    kit_bv_prep; rw [dyn_bv_eq_cast_iff (by simp only [Nat.sub_zero]; omega)]
    apply dynVal_eq_of_bool_iff; apply bv_eq_extract_split_low; omega

kit_rewrite bv_eq_extract_elim3 :
  pEq (pBvExtract (pnum 2) (pnum 3) (pvar 0)) (pvar 1) ↦
    withNumv 2 2 (withNumv 3 3 (withBvWidth 0 0 (pEq (pvar 0)
      (pBvConcat (pvar 1)
        (pBvExtract (pnumx (eSub (eReg 3) (eLit 1))) (pnumx (eLit 0)) (pvar 0))))))
    with [gNumLt (eLit 0) (eReg 3), gNumLt (eReg 3) (eReg 0),
      gNumEq (eAdd (eReg 2) (eLit 1)) (eReg 0)]
  by
    kit_bv_prep; rw [dyn_bv_eq_cast_iff (by omega)]
    apply dynVal_eq_of_bool_iff; apply bv_eq_extract_split_high_of_eq <;> omega

/-! ## 2. Extension Eliminations, Merging & Extract-over-Sign-Extend (9 Rules) -/

kit_rewrite bv_zero_extend_eliminate :
  pBvZeroExt (pnum 1) (pvar 0) ↦ withNumv 1 1 (pBvConcat (bvxZero (eReg 1)) (pvar 0))
    with [gNumLt (eLit 0) (eReg 1)]
  by kit_bv_prep; exact bvzeroExtend_eq_concat_dyn _

kit_rewrite bv_zero_extend_eliminate_0 :
  pBvZeroExt (pnumx (eLit 0)) (pvar 0) ↦ pvar 0
  by kit_bv_prep; apply dynVal_bv_eq (Nat.add_zero _); intro _ _; simp [Ops.Bv.bvzeroExtend]

kit_rewrite bv_sign_extend_eliminate_0 :
  pBvSignExt (pnumx (eLit 0)) (pvar 0) ↦ pvar 0
  by kit_bv_prep; exact bvsignExtend_zero_dyn _

kit_rewrite bv_merge_sign_extend_1 :
  pBvSignExt (pnum 1) (pBvSignExt (pnum 2) (pvar 0)) ↦
    withNumv 1 1 (withNumv 2 2 (pBvSignExt (pnumx (eAdd (eReg 1) (eReg 2))) (pvar 0)))
  by kit_bv_prep; exact bvsignExtend_signExtend_dyn _

kit_rewrite bv_merge_sign_extend_2 :
  pBvSignExt (pnum 1) (pBvZeroExt (pnum 2) (pvar 0)) ↦
    withNumv 1 1 (withNumv 2 2 (pBvZeroExt (pnumx (eAdd (eReg 1) (eReg 2))) (pvar 0)))
    with [gNumLt (eLit 0) (eReg 2)]
  by kit_bv_prep; apply bvsignExtend_zeroExtend_dyn; omega

kit_rewrite bv_merge_zero_extend :
  pBvZeroExt (pnum 1) (pBvZeroExt (pnum 2) (pvar 0)) ↦
    withNumv 1 1 (withNumv 2 2 (pBvZeroExt (pnumx (eAdd (eReg 1) (eReg 2))) (pvar 0)))
  by kit_bv_prep; exact bvzeroExtend_zeroExtend_dyn _

kit_rewrite bv_extract_sign_extend_1 :
  pBvExtract (pnum 1) (pnum 2) (pBvSignExt (pnum 3) (pvar 0)) ↦
    pBvExtract (pvar 1) (pvar 2) (pvar 0)
    with [gNumv 1 1, gNumv 2 2, gWidth 0 0, gNumLe (eReg 2) (eReg 1), gNumLt (eReg 1) (eReg 0)]
  by kit_bv_prep; apply dynVal_eq_of_bv_eq; apply bvextract_signExtend_low <;> omega

kit_rewrite bv_extract_sign_extend_2 :
  pBvExtract (pnum 1) (pnum 2) (pBvSignExt (pnum 3) (pvar 0)) ↦
    withNumv 1 1 (withNumv 2 2 (withNumv 3 3 (withBvWidth 0 0
      (pBvSignExt (pnumx (eSub (eAdd (eReg 1) (eLit 1)) (eReg 0)))
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pvar 2) (pvar 0))))))
    with [gNumLt (eReg 2) (eReg 0), gNumLe (eReg 0) (eReg 1),
      gNumLt (eReg 1) (eAdd (eReg 0) (eReg 3))]
  by kit_bv_prep; apply bvextract_signExtend_split <;> omega

kit_rewrite bv_extract_sign_extend_3 :
  pBvExtract (pnum 1) (pnum 2) (pBvSignExt (pnum 3) (pvar 0)) ↦
    withNumv 1 1 (withNumv 2 2 (withNumv 3 3 (withBvWidth 0 0
      (pBvRepeat (pnumx (eAdd (eSub (eReg 1) (eReg 2)) (eLit 1)))
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))))))
    with [gNumLe (eReg 0) (eReg 2), gNumLe (eReg 2) (eReg 1),
      gNumLt (eReg 1) (eAdd (eReg 0) (eReg 3))]
  by kit_bv_prep; apply bvextract_signExtend_high <;> omega

/-! ## 3. Extend-vs-Constant Equality & `bvult` Rules (10 Rules) -/

kit_rewrite bv_zero_extend_eq_const_1 :
  [pBvUlt (pvar 1) (bvxPow2 (eReg 0) (eReg 2))] ⊢
  pEq (pBvZeroExt (pnum 2) (pvar 0)) (pvar 1) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pEq (pvar 0) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eLit 0)) (pvar 1))))
  by
    kit_bv_prep
    exact dynVal_eq_of_bool_iff (bvzeroExtend_eq_of_lt (by omega) _ _
      (toNat_lt_pow2 (by omega) ‹_›))

kit_rewrite bv_zero_extend_eq_const_2 :
  [pBvUge (pvar 1) (bvxPow2 (eReg 0) (eReg 2))] ⊢
  pEq (pBvZeroExt (pnum 2) (pvar 0)) (pvar 1) ↦ withBvWidth 0 0 (withBvWidth 2 1 pFalse)
  by
    kit_bv_prep
    exact dynVal_eq_of_bool_iff ⟨bvzeroExtend_ne_of_ge _ _ (pow2_le_toNat (by omega) ‹_›),
      False.elim⟩

kit_rewrite bv_sign_extend_eq_const_1 :
  [pOr2
    (pBvUlt (pvar 1) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))
    (pBvUge (pvar 1) (bvxNegPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))] ⊢
  pEq (pBvSignExt (pnum 2) (pvar 0)) (pvar 1) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pEq (pvar 0) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eLit 0)) (pvar 1))))
  by
    kit_bv_prep
    refine dynVal_eq_of_bool_iff (bvsignExtend_eq_of_valid (by omega) _ _ ?_)
    exact Or.imp (toNat_lt_pow2 (by omega)) (negpow2_le_toNat (by omega)) ‹_ ∨ _›

kit_rewrite bv_sign_extend_eq_const_2 :
  [pAnd2
    (pBvUge (pvar 1) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))
    (pBvUlt (pvar 1) (bvxNegPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))] ⊢
  pEq (pBvSignExt (pnum 2) (pvar 0)) (pvar 1) ↦ withBvWidth 0 0 (withBvWidth 2 1 pFalse)
  by
    kit_bv_prep
    have hp := ‹Ops.Bv.bvuge _ _ ∧ Ops.Bv.bvult _ _›
    exact dynVal_eq_of_bool_iff ⟨bvsignExtend_ne_of_mid (by omega) _ _
      (pow2_le_toNat (by omega) hp.1) (toNat_lt_negpow2 (by omega) hp.2), False.elim⟩

kit_rewrite bv_zero_extend_ult_const_1 :
  [pBvUlt (pvar 1) (bvxPow2 (eReg 0) (eReg 2))] ⊢
  pBvUlt (pBvZeroExt (pnum 2) (pvar 0)) (pvar 1) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pBvUlt (pvar 0) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eLit 0)) (pvar 1))))
  by
    kit_bv_prep; rw [bvCmpCastSem_iff (by omega)]
    exact dynVal_eq_of_bool_iff (bvzeroExtend_ult_of_lt (by omega) _ _
      (toNat_lt_pow2 (by omega) ‹_›))

kit_rewrite bv_zero_extend_ult_const_2 :
  [pBvUlt (pvar 1) (bvxPow2 (eReg 0) (eReg 2))] ⊢
  pBvUlt (pvar 1) (pBvZeroExt (pnum 2) (pvar 0)) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pBvUlt (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eLit 0)) (pvar 1)) (pvar 0)))
  by
    kit_bv_prep; rw [bvCmpCastSem_ult_left (by omega)]
    exact dynVal_eq_of_bool_iff (bvult_zeroExtend_of_lt (by omega) _ _
      (toNat_lt_pow2 (by omega) ‹_›))

kit_rewrite bv_sign_extend_ult_const_1 :
  [pOr2
    (pBvUle (pvar 1) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))
    (pBvUge (pvar 1) (bvxNegPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))] ⊢
  pBvUlt (pBvSignExt (pnum 2) (pvar 0)) (pvar 1) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pBvUlt (pvar 0) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eLit 0)) (pvar 1))))
  by
    kit_bv_prep; rw [bvCmpCastSem_iff (by omega)]
    refine dynVal_eq_of_bool_iff (bvsignExtend_ult_const_1 (by omega) _ _ ?_)
    exact Or.imp (toNat_le_pow2 (by omega)) (negpow2_le_toNat (by omega)) ‹_ ∨ _›

kit_rewrite bv_sign_extend_ult_const_2 :
  [pAnd2
    (pBvUge (pvar 1) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))
    (pBvUle (pvar 1) (bvxNegPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))] ⊢
  pBvUlt (pBvSignExt (pnum 2) (pvar 0)) (pvar 1) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
        (bvxVal (eLit 0) (eLit 1))))
  by
    kit_bv_prep
    have hp := ‹Ops.Bv.bvuge _ _ ∧ Ops.Bv.bvule _ _›
    apply dynVal_eq_of_bool_iff
    rw [bvsignExtend_ult_const_2 (by omega) _ _
      (pow2_le_toNat (by omega) hp.1) (toNat_le_negpow2 (by omega) hp.2)]

kit_rewrite bv_sign_extend_ult_const_3 :
  [pOr2
    (pBvUlt (pvar 1) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))
    (pBvUge (pvar 1) (pBvNot (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2))))] ⊢
  pBvUlt (pvar 1) (pBvSignExt (pnum 2) (pvar 0)) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pBvUlt (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eLit 0)) (pvar 1)) (pvar 0)))
  by
    kit_bv_prep; rw [bvCmpCastSem_ult_left (by omega)]
    refine dynVal_eq_of_bool_iff (bvsignExtend_ult_const_3 (by omega) _ _ ?_)
    exact Or.imp (toNat_lt_pow2 (by omega)) (notpow2_le_toNat (by omega)) ‹_ ∨ _›

kit_rewrite bv_sign_extend_ult_const_4 :
  [pAnd2
    (pBvUge (pvar 1) (pBvSub (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2))
      (bvxVal (eLit 1) (eReg 2))))
    (pBvUlt (pvar 1) (bvxNegPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))] ⊢
  pBvUlt (pvar 1) (pBvSignExt (pnum 2) (pvar 0)) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
        (bvxVal (eLit 1) (eLit 1))))
  by
    kit_bv_prep
    have hp := ‹Ops.Bv.bvuge _ _ ∧ Ops.Bv.bvult _ _›
    exact dynVal_eq_of_bool_iff (bvsignExtend_ult_const_4 (by omega) _ _
      (subpow2_le_toNat (by omega) hp.1) (toNat_lt_negpow2 (by omega) hp.2))

/-- All 30 named verified rules in `BvExtract`. -/
def bvExtractNamedRules : List (String × VerifiedRule) :=
  [ ("bv_extract_whole", toVerifiedRule bv_extract_whole)
  , ("bv_extract_extract", toVerifiedRule bv_extract_extract)
  , ("bv_extract_not", toVerifiedRule bv_extract_not)
  , ("bv_extract_concat_1", toVerifiedRule bv_extract_concat_1)
  , ("bv_extract_concat_2", toVerifiedRule bv_extract_concat_2)
  , ("bv_extract_concat_3", toVerifiedRule bv_extract_concat_3)
  , ("bv_extract_concat_4", toVerifiedRule bv_extract_concat_4)
  , ("bv_concat_extract_merge", toVerifiedRule bv_concat_extract_merge)
  , ("bv_eq_extract_elim1", toVerifiedRule bv_eq_extract_elim1)
  , ("bv_eq_extract_elim2", toVerifiedRule bv_eq_extract_elim2)
  , ("bv_eq_extract_elim3", toVerifiedRule bv_eq_extract_elim3)
  , ("bv_zero_extend_eliminate", toVerifiedRule bv_zero_extend_eliminate)
  , ("bv_zero_extend_eliminate_0", toVerifiedRule bv_zero_extend_eliminate_0)
  , ("bv_sign_extend_eliminate_0", toVerifiedRule bv_sign_extend_eliminate_0)
  , ("bv_merge_sign_extend_1", toVerifiedRule bv_merge_sign_extend_1)
  , ("bv_merge_sign_extend_2", toVerifiedRule bv_merge_sign_extend_2)
  , ("bv_merge_zero_extend", toVerifiedRule bv_merge_zero_extend)
  , ("bv_extract_sign_extend_1", toVerifiedRule bv_extract_sign_extend_1)
  , ("bv_extract_sign_extend_2", toVerifiedRule bv_extract_sign_extend_2)
  , ("bv_extract_sign_extend_3", toVerifiedRule bv_extract_sign_extend_3)
  , ("bv_zero_extend_eq_const_1", toVerifiedRule bv_zero_extend_eq_const_1)
  , ("bv_zero_extend_eq_const_2", toVerifiedRule bv_zero_extend_eq_const_2)
  , ("bv_sign_extend_eq_const_1", toVerifiedRule bv_sign_extend_eq_const_1)
  , ("bv_sign_extend_eq_const_2", toVerifiedRule bv_sign_extend_eq_const_2)
  , ("bv_zero_extend_ult_const_1", toVerifiedRule bv_zero_extend_ult_const_1)
  , ("bv_zero_extend_ult_const_2", toVerifiedRule bv_zero_extend_ult_const_2)
  , ("bv_sign_extend_ult_const_1", toVerifiedRule bv_sign_extend_ult_const_1)
  , ("bv_sign_extend_ult_const_2", toVerifiedRule bv_sign_extend_ult_const_2)
  , ("bv_sign_extend_ult_const_3", toVerifiedRule bv_sign_extend_ult_const_3)
  , ("bv_sign_extend_ult_const_4", toVerifiedRule bv_sign_extend_ult_const_4)
  ]

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.BvExtract
