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
# BitVec RARE Rewrite Library: Shifts & Rotations (`BvShift`)

18 kernel-verified (`<= std3`, width-polymorphic) BitVec RARE rewrite rules covering:
- Shifting `0` (`bv_{shl,lshr,ashr}_zero`, 3 rules),
- Shifting by `0` (`bv_{shl,lshr,ashr}_by_const_0`, 3 rules),
- Constant shifts `< w` and `≥ w` (`bv_{shl,lshr,ashr}_by_const_{1,2}`, 6 rules),
- Zero rotations and general modular rotation eliminations (`bv_rotate_{left,right}_zero`,
  `bv_rotate_{left,right}_eliminate_{1,2}`, 6 rules).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.BvShift

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvRareKit

@[expose] public section

/-! ## 1. Shift-of-Zero & Shift-by-Zero Rules (6 Rules) -/

kit_rewrite bv_shl_zero :
  pBvShl (pbvlit 1 0) (pvar 0) ↦ bvxZero (eReg 0) with [gLitZero 1, gWidth 0 0]
  by exact sound_bv_bin_zero_left_zero (op := .bvshl) rfl (fun a => bvshl_zero_left a)

kit_rewrite bv_lshr_zero :
  pBvLshr (pbvlit 1 0) (pvar 0) ↦ bvxZero (eReg 0) with [gLitZero 1, gWidth 0 0]
  by exact sound_bv_bin_zero_left_zero (op := .bvlshr) rfl (fun a => bvlshr_zero_left a)

kit_rewrite bv_ashr_zero :
  pBvAshr (pbvlit 1 0) (pvar 0) ↦ bvxZero (eReg 0) with [gLitZero 1, gWidth 0 0]
  by exact sound_bv_bin_zero_left_zero (op := .bvashr) rfl (fun a => bvashr_zero_left a)

kit_rewrite bv_shl_by_const_0 :
  pBvShl (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvshl) rfl (fun x => Ops.Bv.bvshl_zero x)

kit_rewrite bv_lshr_by_const_0 :
  pBvLshr (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvlshr) rfl (fun x => Ops.Bv.bvlshr_zero x)

kit_rewrite bv_ashr_by_const_0 :
  pBvAshr (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvashr) rfl (fun x => Ops.Bv.bvashr_zero x)

/-! ## 2. Constant Shift Eliminations `< w` and `≥ w` (6 Rules) -/

kit_rewrite bv_shl_by_const_1 :
  pBvShl (pvar 0) (pbvlit 1 0) ↦
    withNumv 1 1 (pBvConcat
      (pBvExtract (pnumx (eSub (eSub (eReg 0) (eReg 1)) (eLit 1))) (pnumx (eLit 0)) (pvar 0))
      (bvxZero (eReg 1)))
    with [gWidth 0 0, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0)]
  by kit_bv_prep; apply bvshl_const_lt <;> assumption

kit_rewrite bv_shl_by_const_2 :
  pBvShl (pvar 0) (pbvlit 1 0) ↦ bvxZero (eReg 0)
    with [gWidth 0 0, gNumv 1 1, gNumLe (eReg 0) (eReg 1)]
  by kit_bv_prep; apply dynVal_eq_of_bv_eq; apply bvshl_const_ge <;> assumption

kit_rewrite bv_lshr_by_const_1 :
  pBvLshr (pvar 0) (pbvlit 1 0) ↦
    withNumv 1 1 (pBvConcat (bvxZero (eReg 1))
      (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)))
    with [gWidth 0 0, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0)]
  by kit_bv_prep; apply bvlshr_const_lt <;> assumption

kit_rewrite bv_lshr_by_const_2 :
  pBvLshr (pvar 0) (pbvlit 1 0) ↦ bvxZero (eReg 0)
    with [gWidth 0 0, gNumv 1 1, gNumLe (eReg 0) (eReg 1)]
  by kit_bv_prep; apply dynVal_eq_of_bv_eq; apply bvlshr_const_ge <;> assumption

kit_rewrite bv_ashr_by_const_1 :
  pBvAshr (pvar 0) (pbvlit 1 0) ↦
    withNumv 1 1 (pBvConcat
      (pBvRepeat (pnumx (eReg 1))
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0)))
      (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)))
    with [gWidth 0 0, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0)]
  by kit_bv_prep; apply bvashr_const_lt <;> assumption

kit_rewrite bv_ashr_by_const_2 :
  pBvAshr (pvar 0) (pbvlit 1 0) ↦
    pBvRepeat (pnumx (eReg 0))
      (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
    with [gWidth 0 0, gNumv 1 1, gNumLe (eReg 0) (eReg 1)]
  by kit_bv_prep; apply bvashr_const_ge <;> assumption

/-! ## 3. Rotation Eliminations (6 Rules) -/

kit_rewrite bv_rotate_left_zero :
  pBvRotL (pnumx (eLit 0)) (pvar 0) ↦ pvar 0
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (Ops.Bv.bvrotateLeft_zero _)

kit_rewrite bv_rotate_right_zero :
  pBvRotR (pnumx (eLit 0)) (pvar 0) ↦ pvar 0
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (Ops.Bv.bvrotateRight_zero _)

kit_rewrite bv_rotate_left_eliminate_1 :
  pBvRotL (pnum 1) (pvar 0) ↦
    withNumv 1 1 (withBvWidth 0 0 (pBvConcat
      (pBvExtract
        (pnumx (eSub (eSub (eReg 0) (eLit 1)) (eMod (eReg 1) (eReg 0))))
        (pnumx (eLit 0)) (pvar 0))
      (pBvExtract
        (pnumx (eSub (eReg 0) (eLit 1)))
        (pnumx (eSub (eReg 0) (eMod (eReg 1) (eReg 0)))) (pvar 0))))
    with [gNumNe (eMod (eReg 1) (eReg 0)) (eLit 0)]
  by kit_bv_prep; apply bvrotateLeft_elim <;> assumption

kit_rewrite bv_rotate_left_eliminate_2 :
  pBvRotL (pnum 1) (pvar 0) ↦ pvar 0
    with [gNumv 1 1, gWidth 0 0, gNumEq (eMod (eReg 1) (eReg 0)) (eLit 0)]
  by kit_bv_prep; apply dynVal_eq_of_bv_eq; apply bvrotateLeft_mod_zero <;> assumption

kit_rewrite bv_rotate_right_eliminate_1 :
  pBvRotR (pnum 1) (pvar 0) ↦
    withNumv 1 1 (withBvWidth 0 0 (pBvConcat
      (pBvExtract
        (pnumx (eSub (eMod (eReg 1) (eReg 0)) (eLit 1)))
        (pnumx (eLit 0)) (pvar 0))
      (pBvExtract
        (pnumx (eSub (eReg 0) (eLit 1)))
        (pnumx (eMod (eReg 1) (eReg 0))) (pvar 0))))
    with [gNumNe (eMod (eReg 1) (eReg 0)) (eLit 0)]
  by kit_bv_prep; apply bvrotateRight_elim <;> assumption

kit_rewrite bv_rotate_right_eliminate_2 :
  pBvRotR (pnum 1) (pvar 0) ↦ pvar 0
    with [gNumv 1 1, gWidth 0 0, gNumEq (eMod (eReg 1) (eReg 0)) (eLit 0)]
  by kit_bv_prep; apply dynVal_eq_of_bv_eq; apply bvrotateRight_mod_zero <;> assumption

/-- All 18 named verified rules in `BvShift`. -/
def bvShiftNamedRules : List (String × VerifiedRule) :=
  [ ("bv_shl_zero", toVerifiedRule bv_shl_zero)
  , ("bv_lshr_zero", toVerifiedRule bv_lshr_zero)
  , ("bv_ashr_zero", toVerifiedRule bv_ashr_zero)
  , ("bv_shl_by_const_0", toVerifiedRule bv_shl_by_const_0)
  , ("bv_lshr_by_const_0", toVerifiedRule bv_lshr_by_const_0)
  , ("bv_ashr_by_const_0", toVerifiedRule bv_ashr_by_const_0)
  , ("bv_shl_by_const_1", toVerifiedRule bv_shl_by_const_1)
  , ("bv_shl_by_const_2", toVerifiedRule bv_shl_by_const_2)
  , ("bv_lshr_by_const_1", toVerifiedRule bv_lshr_by_const_1)
  , ("bv_lshr_by_const_2", toVerifiedRule bv_lshr_by_const_2)
  , ("bv_ashr_by_const_1", toVerifiedRule bv_ashr_by_const_1)
  , ("bv_ashr_by_const_2", toVerifiedRule bv_ashr_by_const_2)
  , ("bv_rotate_left_zero", toVerifiedRule bv_rotate_left_zero)
  , ("bv_rotate_right_zero", toVerifiedRule bv_rotate_right_zero)
  , ("bv_rotate_left_eliminate_1", toVerifiedRule bv_rotate_left_eliminate_1)
  , ("bv_rotate_left_eliminate_2", toVerifiedRule bv_rotate_left_eliminate_2)
  , ("bv_rotate_right_eliminate_1", toVerifiedRule bv_rotate_right_eliminate_1)
  , ("bv_rotate_right_eliminate_2", toVerifiedRule bv_rotate_right_eliminate_2)
  ]

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.BvShift
