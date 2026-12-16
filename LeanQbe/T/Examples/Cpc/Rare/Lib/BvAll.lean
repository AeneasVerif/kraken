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
# CPC RARE BitVec Library — Consolidated Rules & Verified ROM Surface (`Cpc.Rare.Lib.BvAll`)

Consolidates all 171 kernel-verified width-polymorphic BitVec RARE rules across
`BvBasic` (51), `BvBitwise` (36), `BvArith` (36), `BvShift` (18), and `BvExtract` (30),
and exposes the verified `"CPCR"` ROM encoder surface (`bvRomBytes?`, `bvRom_encode_sound`,
`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib

open LeanQbe.T.Examples.Cpc LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack LeanQbe.T.Examples.Cpc.Rare.Lib.BvRareKit

namespace BvBasic

private theorem bvcomp_elim_eq {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvcomp x y = Ops.Core.smtIte (x = y) (1#1) (0#1) := by
  unfold Ops.Bv.bvcomp Ops.Core.smtIte
  by_cases h : x = y
  · simp [h]
  · simp [h, beq_false_of_ne h]

private theorem bvcomp_comm_eq {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvcomp x y = Ops.Bv.bvcomp y x := by
  unfold Ops.Bv.bvcomp
  by_cases h : x = y
  · simp [h]
  · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

@[expose] public section

/-! ## 1. `bvcomp` & Order Eliminations (21 Rules) -/

kit_rewrite bv_comp_eliminate :
  pBvComp (pvar 0) (pvar 1) ↦
    pIte (pEq (pvar 0) (pvar 1)) (bvxVal (eLit 1) (eLit 1)) (bvxVal (eLit 0) (eLit 1))
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (bvcomp_elim_eq _ _)

kit_rewrite bv_commutative_comp :
  pBvComp (pvar 0) (pvar 1) ↦ pBvComp (pvar 1) (pvar 0)
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (bvcomp_comm_eq _ _)

kit_rewrite bv_comp_self :
  pBvComp (pvar 0) (pvar 0) ↦ bvxVal (eLit 1) (eLit 1)
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (by simp [Ops.Bv.bvcomp])

kit_rewrite bv_sge_eliminate :
  pBvSge (pvar 0) (pvar 1) ↦ pBvSle (pvar 1) (pvar 0)
  by exact sound_bv_cmp_swap (op1 := .bvsge) (op2 := .bvsle) rfl rfl (fun _ _ => Iff.rfl)

kit_rewrite bv_sgt_eliminate :
  pBvSgt (pvar 0) (pvar 1) ↦ pBvSlt (pvar 1) (pvar 0)
  by exact sound_bv_cmp_swap (op1 := .bvsgt) (op2 := .bvslt) rfl rfl (fun _ _ => Iff.rfl)

kit_rewrite bv_uge_eliminate :
  pBvUge (pvar 0) (pvar 1) ↦ pBvUle (pvar 1) (pvar 0)
  by exact sound_bv_cmp_swap (op1 := .bvuge) (op2 := .bvule) rfl rfl (fun _ _ => Iff.rfl)

kit_rewrite bv_ugt_eliminate :
  pBvUgt (pvar 0) (pvar 1) ↦ pBvUlt (pvar 1) (pvar 0)
  by exact sound_bv_cmp_swap (op1 := .bvugt) (op2 := .bvult) rfl rfl (fun _ _ => Iff.rfl)

kit_rewrite bv_sle_eliminate :
  pBvSle (pvar 0) (pvar 1) ↦ pNot (pBvSlt (pvar 1) (pvar 0))
  by
    exact sound_bv_cmp_not_swap (op1 := .bvsle) (op2 := .bvslt) rfl rfl fun x y => by
      simp [bvCmpSem, Ops.Bv.bvsle_iff, Ops.Bv.bvslt_iff]

kit_rewrite bv_ule_eliminate :
  pBvUle (pvar 0) (pvar 1) ↦ pNot (pBvUlt (pvar 1) (pvar 0))
  by
    exact sound_bv_cmp_not_swap (op1 := .bvule) (op2 := .bvult) rfl rfl fun x y => by
      simp [bvCmpSem, Ops.Bv.bvule_iff, Ops.Bv.bvult_iff]

kit_rewrite bv_not_ult :
  pNot (pBvUlt (pvar 0) (pvar 1)) ↦ pBvUle (pvar 1) (pvar 0)
  by
    exact sound_not_bv_cmp_swap (op1 := .bvult) (op2 := .bvule) rfl rfl fun x y => by
      simp [bvCmpSem, Ops.Bv.bvult_iff, Ops.Bv.bvule_iff]

kit_rewrite bv_not_ule :
  pNot (pBvUle (pvar 0) (pvar 1)) ↦ pBvUlt (pvar 1) (pvar 0)
  by
    exact sound_not_bv_cmp_swap (op1 := .bvule) (op2 := .bvult) rfl rfl fun x y => by
      simp [bvCmpSem, Ops.Bv.bvult_iff, Ops.Bv.bvule_iff]

kit_rewrite bv_not_slt :
  pNot (pBvSlt (pvar 0) (pvar 1)) ↦ pBvSle (pvar 1) (pvar 0)
  by
    exact sound_not_bv_cmp_swap (op1 := .bvslt) (op2 := .bvsle) rfl rfl fun x y => by
      simp [bvCmpSem, Ops.Bv.bvslt_iff, Ops.Bv.bvsle_iff]

kit_rewrite bv_not_sle :
  pNot (pBvSle (pvar 0) (pvar 1)) ↦ pBvSlt (pvar 1) (pvar 0)
  by
    exact sound_not_bv_cmp_swap (op1 := .bvsle) (op2 := .bvslt) rfl rfl fun x y => by
      simp [bvCmpSem, Ops.Bv.bvslt_iff, Ops.Bv.bvsle_iff]

kit_rewrite bv_lt_self :
  pBvSlt (pvar 0) (pvar 0) ↦ pFalse
  by
    exact sound_bv_cmp_refl_false (op := .bvslt) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvslt_iff]

kit_rewrite bv_sle_self :
  pBvSle (pvar 0) (pvar 0) ↦ pTrue
  by
    exact sound_bv_cmp_refl_true (op := .bvsle) rfl fun x => by
      simp [bvCmpSem, NodeOp.casesOn, Ops.Bv.bvsle_iff]

kit_rewrite bv_sgt_self :
  pBvSgt (pvar 0) (pvar 0) ↦ pFalse
  by
    exact sound_bv_cmp_refl_false (op := .bvsgt) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvsgt_iff]

kit_rewrite bv_sge_self :
  pBvSge (pvar 0) (pvar 0) ↦ pTrue
  by
    exact sound_bv_cmp_refl_true (op := .bvsge) rfl fun x => by
      simp [bvCmpSem, NodeOp.casesOn, Ops.Bv.bvsge_iff]

kit_rewrite bv_ult_self :
  pBvUlt (pvar 0) (pvar 0) ↦ pFalse
  by
    exact sound_bv_cmp_refl_false (op := .bvult) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvult_iff]

kit_rewrite bv_ule_self :
  pBvUle (pvar 0) (pvar 0) ↦ pTrue
  by
    exact sound_bv_cmp_refl_true (op := .bvule) rfl fun x => by
      simp [bvCmpSem, NodeOp.casesOn, Ops.Bv.bvule_iff]

kit_rewrite bv_ugt_self :
  pBvUgt (pvar 0) (pvar 0) ↦ pFalse
  by
    exact sound_bv_cmp_refl_false (op := .bvugt) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvugt_iff]

kit_rewrite bv_uge_self :
  pBvUge (pvar 0) (pvar 0) ↦ pTrue
  by
    exact sound_bv_cmp_refl_true (op := .bvuge) rfl fun x => by
      simp [bvCmpSem, NodeOp.casesOn, Ops.Bv.bvuge_iff]

/-! ## 2. Boundary Comparisons & `bvurem` Order (9 Rules) -/

kit_rewrite bv_ule_zero :
  pBvUle (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦
    pEq (pvar 0) (bvxZero (eReg 0)) with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bool_iff (bvule_zero_iff _)

kit_rewrite bv_ult_one :
  pBvUlt (pvar 0) (withBvWidth 0 0 (bvxVal (eLit 1) (eReg 0))) ↦
    pEq (pvar 0) (bvxZero (eReg 0)) with [gWidth 0 0]
  by kit_bv_prep; apply dynVal_eq_of_bool_iff; apply bvult_one_iff; omega

kit_rewrite bv_ult_zero_1 :
  pBvUlt (pbvlit 1 0) (pvar 0) ↦
    pNot (pEq (pvar 0) (bvxZero (eReg 0))) with [gLitZero 1, gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bool_iff (bvult_zero_left_iff _)

kit_rewrite bv_ult_zero_2 :
  pBvUlt (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pFalse with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bool_iff ⟨Ops.Bv.bvult_zero_false _, False.elim⟩

kit_rewrite bv_zero_ule :
  pBvUle (pbvlit 1 0) (pvar 0) ↦ pTrue with [gLitZero 1, gWidth 0 0]
  by
    kit_bv_prep
    exact dynVal_eq_of_bool_iff ⟨fun _ => trivial, fun _ => by simp [Ops.Bv.bvule_iff]⟩

kit_rewrite bv_ule_max :
  pBvUle (pvar 0) (withBvWidth 0 0 (bvxOnes (eReg 0))) ↦ pTrue with [gWidth 0 0]
  by
    kit_bv_prep
    exact dynVal_eq_of_bool_iff ⟨fun _ => trivial, fun _ => by
      simp only [Ops.Bv.bvule_iff, BitVec.toNat_allOnes]; have := BitVec.isLt ‹_›; omega⟩

kit_rewrite bv_ult_ones :
  pBvUlt (pvar 0) (withBvWidth 0 0 (bvxOnes (eReg 0))) ↦
    pNot (pEq (pvar 0) (bvxOnes (eReg 0))) with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bool_iff (bvult_allOnes_iff _)

kit_rewrite bv_ult_add_one :
  pBvUlt (pvar 0) (pBvAdd2 (pvar 1) (withBvWidth 0 1 (bvxVal (eLit 1) (eReg 0)))) ↦
    pAnd2 (pNot (pEq (pvar 1) (bvxOnes (eReg 0)))) (pBvUle (pvar 0) (pvar 1)) with [gWidth 0 1]
  by kit_bv_prep; apply dynVal_eq_of_bool_iff; apply bvult_add_one_iff; omega

kit_rewrite bv_ugt_urem :
  pBvUgt (pBvUrem (pvar 0) (pvar 1)) (pvar 1) ↦
    withBvWidth 0 1 (pAnd2 (pEq (pvar 1) (bvxZero (eReg 0))) (pBvUgt (pvar 0) (bvxZero (eReg 0))))
    with [gWidth 0 1]
  by kit_bv_prep; exact dynVal_eq_of_bool_iff (bvugt_bvurem_iff _ _)

/-! ## 3. Complement & XOR Equality Solving (3 Rules) -/

kit_rewrite bv_not_neq :
  pEq (pvar 0) (pBvNot (pvar 0)) ↦ pFalse with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bool_iff ⟨bvnot_ne_self (by omega) _, False.elim⟩

kit_rewrite bv_eq_not_solve :
  pEq (pEq (pBvNot (pvar 0)) (pvar 1)) (pEq (pvar 0) (pBvNot (pvar 1))) ↦ pTrue
  by
    kit_bv_prep
    exact dynVal_eq_of_bool_iff ⟨fun _ => trivial, fun _ => propext (bv_eq_not_iff _ _)⟩

kit_rewrite bv_eq_xor_solve :
  pEq (pEq (pBvXor2 (pvar 0) (pvar 1)) (pvar 2)) (pEq (pvar 0) (pBvXor2 (pvar 2) (pvar 1))) ↦ pTrue
  by
    kit_bv_prep
    exact dynVal_eq_of_bool_iff ⟨fun _ => trivial, fun _ => propext (bv_eq_xor_iff _ _ _)⟩

/-! ## 4. 1-Bit `bvite` Simplifications & Branch Merging (12 Rules) -/

kit_rewrite bv_ite_equal_children :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1) (pvar 1) ↦ pvar 1
  by kit_bv_prep; exact congrArg (Sigma.mk _) (Ops.Core.ite_same _ _)

kit_rewrite bv_ite_equal_cond_1 :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1) (pvar 2)) (pvar 3) ↦
    pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1) (pvar 3)
  by kit_bv_prep; kit_bv1_cases

kit_rewrite bv_ite_equal_cond_2 :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1)
    (pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)) ↦
    pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1) (pvar 3)
  by kit_bv_prep; kit_bv1_cases

kit_rewrite bv_ite_equal_cond_3 :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1) (pvar 2))
    (pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 3) (pvar 4)) ↦
    pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1) (pvar 4)
  by kit_bv_prep; kit_bv1_cases

kit_rewrite bv_ite_merge_then_if :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (pIte (pEq (pvar 1) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)) (pvar 2) ↦
    pIte (pEq (pBvAnd2 (pvar 0) (pBvNot (pvar 1))) (bvxVal (eLit 1) (eLit 1))) (pvar 3) (pvar 2)
  by kit_bv_prep; kit_bv1_cases2

kit_rewrite bv_ite_merge_else_if :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (pIte (pEq (pvar 1) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)) (pvar 3) ↦
    pIte (pEq (pBvAnd2 (pvar 0) (pvar 1)) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)
  by kit_bv_prep; kit_bv1_cases2

kit_rewrite bv_ite_merge_then_else :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 2)
    (pIte (pEq (pvar 1) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)) ↦
    pIte (pEq (pBvAnd2 (pBvNot (pvar 0)) (pBvNot (pvar 1))) (bvxVal (eLit 1) (eLit 1)))
      (pvar 3) (pvar 2)
  by kit_bv_prep; kit_bv1_cases2

kit_rewrite bv_ite_merge_else_else :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 3)
    (pIte (pEq (pvar 1) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)) ↦
    pIte (pEq (pBvAnd2 (pBvNot (pvar 0)) (pvar 1)) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)
  by kit_bv_prep; kit_bv1_cases2

kit_rewrite bv_ite_const_children_1 :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (bvxVal (eLit 0) (eLit 1)) (bvxVal (eLit 1) (eLit 1)) ↦ pBvNot (pvar 0)
  by kit_bv_prep; kit_bv1_cases

kit_rewrite bv_ite_const_children_2 :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (bvxVal (eLit 1) (eLit 1)) (bvxVal (eLit 0) (eLit 1)) ↦ pvar 0
  by kit_bv_prep; kit_bv1_cases

kit_rewrite bv_ite_width_one :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (bvxVal (eLit 1) (eLit 1)) (bvxVal (eLit 0) (eLit 1)) ↦ pvar 0
  by exact bv_ite_const_children_2.sound

kit_rewrite bv_ite_width_one_not :
  pIte (pEq (pvar 0) (bvxVal (eLit 0) (eLit 1)))
    (bvxVal (eLit 1) (eLit 1)) (bvxVal (eLit 0) (eLit 1)) ↦ pBvNot (pvar 0)
  by kit_bv_prep; kit_bv1_cases

/-! ## 5. `ArithBvConv` Conversions (`uf_*`, 6 Rules) -/

kit_rewrite uf_bv2nat_int2bv :
  pIntToBv (pnum 1) (pUbvToInt (pvar 0)) ↦ pvar 0
    with [gNumv 1 1, gWidth 0 0, gNumEq (eReg 1) (eReg 0)]
  by kit_bv_prep; subst_vars; exact dynVal_eq_of_bv_eq (Ops.Bv.intToBv_ubvToInt _)

kit_rewrite uf_bv2nat_int2bv_extend :
  pIntToBv (pnum 1) (pUbvToInt (pvar 0)) ↦
    withNumv 1 1 (withBvWidth 0 0 (pBvConcat (bvxZero (eSub (eReg 1) (eReg 0))) (pvar 0)))
    with [gNumLt (eReg 0) (eReg 1)]
  by kit_bv_prep; apply intToBv_ubvToInt_extend_dyn; omega

kit_rewrite uf_bv2nat_int2bv_extract :
  pIntToBv (pnum 1) (pUbvToInt (pvar 0)) ↦
    withNumv 1 1 (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0))
    with [gWidth 0 0, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0)]
  by kit_bv_prep; apply intToBv_ubvToInt_extract_dyn; omega

kit_rewrite uf_int2bv_bvult_equiv :
  pBvUlt (pvar 0) (pvar 1) ↦ pIntLt (pUbvToInt (pvar 0)) (pUbvToInt (pvar 1))
  by
    kit_bv_prep
    exact dynVal_eq_of_bool_iff (by simp [Ops.Bv.bvult_iff, Ops.Ints.intLt, Ops.Bv.ubvToInt])

kit_rewrite uf_int2bv_bvule_equiv :
  pBvUle (pvar 0) (pvar 1) ↦ pIntLe (pUbvToInt (pvar 0)) (pUbvToInt (pvar 1))
  by
    kit_bv_prep
    exact dynVal_eq_of_bool_iff (by simp [Ops.Bv.bvule_iff, Ops.Ints.intLe, Ops.Bv.ubvToInt])

kit_rewrite uf_bv2nat_geq_elim :
  pIntGe (pUbvToInt (pvar 0)) (pnumx (eLit 0)) ↦ pTrue
  by
    kit_bv_prep
    exact dynVal_eq_of_bool_iff ⟨fun _ => trivial, fun _ => Ops.Bv.ubvToInt_nonneg _⟩

/-- All 51 named verified rules in `BvBasic`. -/
def bvBasicNamedRules : List (String × VerifiedRule) :=
  [ ("bv_comp_eliminate", toVerifiedRule bv_comp_eliminate)
  , ("bv_commutative_comp", toVerifiedRule bv_commutative_comp)
  , ("bv_comp_self", toVerifiedRule bv_comp_self)
  , ("bv_sge_eliminate", toVerifiedRule bv_sge_eliminate)
  , ("bv_sgt_eliminate", toVerifiedRule bv_sgt_eliminate)
  , ("bv_uge_eliminate", toVerifiedRule bv_uge_eliminate)
  , ("bv_ugt_eliminate", toVerifiedRule bv_ugt_eliminate)
  , ("bv_sle_eliminate", toVerifiedRule bv_sle_eliminate)
  , ("bv_ule_eliminate", toVerifiedRule bv_ule_eliminate)
  , ("bv_not_ult", toVerifiedRule bv_not_ult)
  , ("bv_not_ule", toVerifiedRule bv_not_ule)
  , ("bv_not_slt", toVerifiedRule bv_not_slt)
  , ("bv_not_sle", toVerifiedRule bv_not_sle)
  , ("bv_lt_self", toVerifiedRule bv_lt_self)
  , ("bv_sle_self", toVerifiedRule bv_sle_self)
  , ("bv_sgt_self", toVerifiedRule bv_sgt_self)
  , ("bv_sge_self", toVerifiedRule bv_sge_self)
  , ("bv_ult_self", toVerifiedRule bv_ult_self)
  , ("bv_ule_self", toVerifiedRule bv_ule_self)
  , ("bv_ugt_self", toVerifiedRule bv_ugt_self)
  , ("bv_uge_self", toVerifiedRule bv_uge_self)
  , ("bv_ule_zero", toVerifiedRule bv_ule_zero)
  , ("bv_ult_one", toVerifiedRule bv_ult_one)
  , ("bv_ult_zero_1", toVerifiedRule bv_ult_zero_1)
  , ("bv_ult_zero_2", toVerifiedRule bv_ult_zero_2)
  , ("bv_zero_ule", toVerifiedRule bv_zero_ule)
  , ("bv_ule_max", toVerifiedRule bv_ule_max)
  , ("bv_ult_ones", toVerifiedRule bv_ult_ones)
  , ("bv_ult_add_one", toVerifiedRule bv_ult_add_one)
  , ("bv_ugt_urem", toVerifiedRule bv_ugt_urem)
  , ("bv_not_neq", toVerifiedRule bv_not_neq)
  , ("bv_eq_not_solve", toVerifiedRule bv_eq_not_solve)
  , ("bv_eq_xor_solve", toVerifiedRule bv_eq_xor_solve)
  , ("bv_ite_equal_children", toVerifiedRule bv_ite_equal_children)
  , ("bv_ite_equal_cond_1", toVerifiedRule bv_ite_equal_cond_1)
  , ("bv_ite_equal_cond_2", toVerifiedRule bv_ite_equal_cond_2)
  , ("bv_ite_equal_cond_3", toVerifiedRule bv_ite_equal_cond_3)
  , ("bv_ite_merge_then_if", toVerifiedRule bv_ite_merge_then_if)
  , ("bv_ite_merge_else_if", toVerifiedRule bv_ite_merge_else_if)
  , ("bv_ite_merge_then_else", toVerifiedRule bv_ite_merge_then_else)
  , ("bv_ite_merge_else_else", toVerifiedRule bv_ite_merge_else_else)
  , ("bv_ite_const_children_1", toVerifiedRule bv_ite_const_children_1)
  , ("bv_ite_const_children_2", toVerifiedRule bv_ite_const_children_2)
  , ("bv_ite_width_one", toVerifiedRule bv_ite_width_one)
  , ("bv_ite_width_one_not", toVerifiedRule bv_ite_width_one_not)
  , ("uf_bv2nat_int2bv", toVerifiedRule uf_bv2nat_int2bv)
  , ("uf_bv2nat_int2bv_extend", toVerifiedRule uf_bv2nat_int2bv_extend)
  , ("uf_bv2nat_int2bv_extract", toVerifiedRule uf_bv2nat_int2bv_extract)
  , ("uf_int2bv_bvult_equiv", toVerifiedRule uf_int2bv_bvult_equiv)
  , ("uf_int2bv_bvule_equiv", toVerifiedRule uf_int2bv_bvule_equiv)
  , ("uf_bv2nat_geq_elim", toVerifiedRule uf_bv2nat_geq_elim)
  ]

end

end BvBasic

namespace BvBitwise

private theorem compl_pair_not_left {tm : TheoryModel} {si : SemInst tm} {w : Nat}
    {x1 x2 : BitVec w}
    (hd1 : PatDenotes tm si (pBvNot (pvar 0)) ⟨.bv w, x1⟩)
    (hd2 : PatDenotes tm si (pvar 0) ⟨.bv w, x2⟩) :
    ∃ x : BitVec w, si.terms 0 = some ⟨.bv w, x⟩ ∧
      ((x1 = Ops.Bv.bvnot x ∧ x2 = x) ∨ (x1 = x ∧ x2 = Ops.Bv.bvnot x)) := by
  rcases den_bvnot hd1 with ⟨_, x, hx, hEq⟩
  have hw := SmtSort.bv.inj (Sigma.mk.inj hEq).1; subst hw
  cases dynVal_bv_inj hEq; cases den_var_bv_same hx hd2
  exact ⟨x2, hx, .inl ⟨rfl, rfl⟩⟩

private theorem compl_pair_not_right {tm : TheoryModel} {si : SemInst tm} {w : Nat}
    {x1 x2 : BitVec w}
    (hd1 : PatDenotes tm si (pvar 0) ⟨.bv w, x1⟩)
    (hd2 : PatDenotes tm si (pBvNot (pvar 0)) ⟨.bv w, x2⟩) :
    ∃ x : BitVec w, si.terms 0 = some ⟨.bv w, x⟩ ∧
      ((x1 = Ops.Bv.bvnot x ∧ x2 = x) ∨ (x1 = x ∧ x2 = Ops.Bv.bvnot x)) := by
  rcases den_bvnot hd2 with ⟨_, x, hx, hEq⟩
  have hw := SmtSort.bv.inj (Sigma.mk.inj hEq).1; subst hw
  cases dynVal_bv_inj hEq; cases den_var_bv_same hx hd1
  exact ⟨x1, hx, .inr ⟨rfl, rfl⟩⟩

@[expose] public section

/-! ## 1. Bitwise Eliminations & Identities (18 Rules) -/

kit_rewrite bv_nand_eliminate :
  pBvNand (pvar 0) (pvar 1) ↦ pBvNot (pBvAnd2 (pvar 0) (pvar 1))
  by exact sound_bv_bin_elim_not (op1 := .bvnand) (op2 := .bvand) rfl rfl (fun _ _ => rfl)

kit_rewrite bv_nor_eliminate :
  pBvNor (pvar 0) (pvar 1) ↦ pBvNot (pBvOr2 (pvar 0) (pvar 1))
  by exact sound_bv_bin_elim_not (op1 := .bvnor) (op2 := .bvor) rfl rfl (fun _ _ => rfl)

kit_rewrite bv_xnor_eliminate :
  pBvXnor (pvar 0) (pvar 1) ↦ pBvNot (pBvXor2 (pvar 0) (pvar 1))
  by exact sound_bv_bin_elim_not (op1 := .bvxnor) (op2 := .bvxor) rfl rfl (fun _ _ => rfl)

kit_rewrite bv_not_idemp :
  pBvNot (pBvNot (pvar 0)) ↦ pvar 0
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (Ops.Bv.bvnot_not _)

kit_rewrite bv_not_zero :
  pBvNot (pbvlit 0 0) ↦ bvxOnes (eReg 0) with [gLitZero 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (bvnot_zero_eq_allOnes _)

kit_rewrite bv_not_ones :
  pBvNot (pbvlit 0 0) ↦ bvxZero (eReg 0) with [gLitOnes 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (bvnot_allOnes_eq_zero _)

kit_rewrite bv_commutative_and :
  pBvAnd2 (pvar 0) (pvar 1) ↦ pBvAnd2 (pvar 1) (pvar 0)
  by exact sound_bv_nary2_comm (op := .bvand) rfl (fun x y => Ops.Bv.bvand_comm x y)

kit_rewrite bv_commutative_or :
  pBvOr2 (pvar 0) (pvar 1) ↦ pBvOr2 (pvar 1) (pvar 0)
  by exact sound_bv_nary2_comm (op := .bvor) rfl (fun x y => Ops.Bv.bvor_comm x y)

kit_rewrite bv_commutative_xor :
  pBvXor2 (pvar 0) (pvar 1) ↦ pBvXor2 (pvar 1) (pvar 0)
  by exact sound_bv_nary2_comm (op := .bvxor) rfl (fun x y => Ops.Bv.bvxor_comm x y)

kit_rewrite bv_and_self :
  pBvAnd2 (pvar 0) (pvar 0) ↦ pvar 0
  by exact sound_bv_nary2_idemp (op := .bvand) rfl (fun _ => BitVec.and_self)

kit_rewrite bv_or_self :
  pBvOr2 (pvar 0) (pvar 0) ↦ pvar 0
  by exact sound_bv_nary2_idemp (op := .bvor) rfl (fun _ => BitVec.or_self)

kit_rewrite bv_xor_duplicate :
  pBvXor2 (pvar 0) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (Ops.Bv.bvxor_self _)

kit_rewrite bv_and_zero :
  pBvAnd2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ bvxZero (eReg 0) with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq BitVec.and_zero

kit_rewrite bv_and_ones :
  pBvAnd2 (pvar 0) (withBvWidth 0 0 (bvxOnes (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (Ops.Bv.bvand_allOnes _)

kit_rewrite bv_or_zero :
  pBvOr2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (Ops.Bv.bvor_zero _)

kit_rewrite bv_or_ones :
  pBvOr2 (pvar 0) (withBvWidth 0 0 (bvxOnes (eReg 0))) ↦ bvxOnes (eReg 0) with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq BitVec.or_allOnes

kit_rewrite bv_xor_zero :
  pBvXor2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq BitVec.xor_zero

kit_rewrite bv_xor_not :
  pBvXor2 (pBvNot (pvar 0)) (pBvNot (pvar 1)) ↦ pBvXor2 (pvar 0) (pvar 1)
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (bvxor_not_not _ _)

/-! ## 2. Variadic Bitwise Simplifications (9 Rules) -/

kit_rewrite bv_not_xor :
  pBvNot (pBvXorV [pvar 0, plist 0]) ↦ pBvXorV [pBvNot (pvar 0), plist 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvnot hL with ⟨w, z, hz, rfl⟩
    rcases den_appv_bv (op := .bvxor) rfl hz with ⟨_, _, ⟨dx, _, rfl, hdx, slL, t0, rfl, hslL, ht0⟩,
      hMapL, _, rfl⟩
    cases ht0; rw [List.append_nil] at hMapL
    rcases list_cons_eq_map_bv hMapL with ⟨x, asL, rfl, rfl, hSlLMap⟩
    rcases den_appv_bv_any (op := .bvxor) rfl hR (.inl rfl) with
      ⟨wR, _, _, ⟨dnx, _, rfl, hdnx, slR, t1, rfl, hslR, ht1⟩, hMapR, _, rfl⟩
    cases ht1; rw [List.append_nil] at hMapR
    rcases list_cons_eq_map_bv hMapR with ⟨nx, asR, rfl, rfl, hSlRMap⟩
    rcases den_bvnot hdnx with ⟨wx, x2, hx2, hnxEq⟩
    have hwx : wR = wx := SmtSort.bv.inj (Sigma.mk.inj hnxEq).1; subst hwx
    cases dynVal_bv_inj hnxEq
    rcases den_var_bv_eq hdx hx2 with ⟨rfl, rfl⟩
    rw [den_list_eq hslL hslR, hSlRMap] at hSlLMap
    cases map_bv_inj hSlLMap
    apply dynVal_eq_of_bv_eq
    rw [bvFold_cons (op := .bvxor) rfl, bvFold_cons (op := .bvxor) rfl]; dsimp only [bvNary2Sem]
    exact bvnot_bvxor_left x (bvVariadicFold .bvxor asL)

kit_rewrite bv_xor_ones :
  pBvXorV [plist 0, pbvlit 0 0, plist 1] ↦ pBvNot (pBvXorV [plist 0, plist 1] true)
    with [gLitOnes 0]
  by
    intro tm si hg _ vL vR hL hR hsort
    have hgo : SemGuardHolds tm si (gLitOnes 0) := hg _ (List.mem_cons_self ..)
    rcases den_appv_bv_any (op := .bvxor) rfl hL (.inl rfl) with
      ⟨w, _, _, ⟨s0, _, rfl, hs0, dlit, _, rfl, hdlit, s1, t3, rfl, hs1, ht3⟩, hMapL, _, rfl⟩
    cases ht3; rw [List.append_nil] at hMapL
    rcases list_append_eq_map_bv hMapL with ⟨a0, rest1, rfl, hs0Map, hRest1⟩
    rcases list_cons_eq_map_bv hRest1 with ⟨onesV, a1, rfl, rfl, hs1Map⟩
    rcases den_bvlit_bv hdlit with ⟨_, _, _, _, rfl, ht0, _⟩
    haveI : TermRegVal si 0 ⟨.bv w, _⟩ := ⟨ht0⟩
    have hAll1 := sg_gLitOnes_bv hgo
    rcases den_bvnot hR with ⟨wR, rVal, hrDen, rfl⟩
    have hwEq : w = wR := SmtSort.bv.inj hsort; subst hwEq
    rcases den_appv_bv (op := .bvxor) rfl hrDen with
      ⟨_, _, ⟨s0R, _, rfl, hs0R, s1R, tr2, rfl, hs1R, htr2⟩, hMapR, _, rfl⟩
    cases htr2; rw [List.append_nil] at hMapR
    rcases list_append_eq_map_bv hMapR with ⟨b0, b1, rfl, hb0Map, hb1Map⟩
    rw [den_list_eq hs0 hs0R, hb0Map] at hs0Map
    rw [den_list_eq hs1 hs1R, hb1Map] at hs1Map
    cases map_bv_inj hs0Map; cases map_bv_inj hs1Map
    apply dynVal_eq_of_bv_eq
    rw [hAll1, bvFold_append (op := .bvxor) rfl, bvFold_cons (op := .bvxor) rfl,
      bvFold_append (op := .bvxor) rfl]; dsimp only [bvNary2Sem]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; simp [Ops.Bv.bvxor, Ops.Bv.bvnot, hi]

kit_rewrite bv_and_simplify_1 :
  pBvAndV [plist 0, pBvNot (pvar 0), plist 1, pvar 0, plist 2] ↦
    withBvWidth 0 0 (bvxZero (eReg 0))
  by exact sound_bv_and_appv_compl (by intro _ h; cases h) (by intro _ h; cases h)
       compl_pair_not_left

kit_rewrite bv_and_simplify_2 :
  pBvAndV [plist 0, pvar 0, plist 1, pBvNot (pvar 0), plist 2] ↦
    withBvWidth 0 0 (bvxZero (eReg 0))
  by exact sound_bv_and_appv_compl (by intro _ h; cases h) (by intro _ h; cases h)
       compl_pair_not_right

kit_rewrite bv_or_simplify_1 :
  pBvOrV [plist 0, pBvNot (pvar 0), plist 1, pvar 0, plist 2] ↦
    pBvNot (withBvWidth 0 0 (bvxZero (eReg 0)))
  by exact sound_bv_or_appv_compl (by intro _ h; cases h) (by intro _ h; cases h)
       compl_pair_not_left

kit_rewrite bv_or_simplify_2 :
  pBvOrV [plist 0, pvar 0, plist 1, pBvNot (pvar 0), plist 2] ↦
    pBvNot (withBvWidth 0 0 (bvxZero (eReg 0)))
  by exact sound_bv_or_appv_compl (by intro _ h; cases h) (by intro _ h; cases h)
       compl_pair_not_right

kit_rewrite bv_xor_simplify_1 :
  pBvXorV [plist 0, pvar 0, plist 1, pvar 0, plist 2] ↦
    pBvXorV [plist 0, plist 1, plist 2] true
  by exact sound_bv_xor_appv_dup

kit_rewrite bv_xor_simplify_2 :
  pBvXorV [plist 0, pvar 0, plist 1, pBvNot (pvar 0), plist 2] ↦
    pBvNot (pBvXorV [plist 0, plist 1, plist 2] true)
  by
    refine sound_bv_xor_appv_compl (by intro _ h; cases h) (by intro _ h; cases h) ?_
    intro _ _ _ _ _ hd1 hd2
    rcases compl_pair_not_right hd1 hd2 with ⟨x, _, h⟩; exact ⟨x, h⟩

kit_rewrite bv_xor_simplify_3 :
  pBvXorV [plist 0, pBvNot (pvar 0), plist 1, pvar 0, plist 2] ↦
    pBvNot (pBvXorV [plist 0, plist 1, plist 2] true)
  by
    refine sound_bv_xor_appv_compl (by intro _ h; cases h) (by intro _ h; cases h) ?_
    intro _ _ _ _ _ hd1 hd2
    rcases compl_pair_not_left hd1 hd2 with ⟨x, _, h⟩; exact ⟨x, h⟩

/-! ## 3. Bitwise-over-Concat Pullup Rules (9 Rules) -/

kit_rewrite bv_and_concat_pullup :
  pBvAnd2 (pBvConcat (pvar 0) (pvar 1)) (pBvConcat (pvar 2) (pvar 3)) ↦
    pBvConcat (pBvAnd2 (pvar 0) (pvar 2)) (pBvAnd2 (pvar 1) (pvar 3))
  by exact sound_bv_concat_pullup1 (op := .bvand) rfl (fun x z y u => bvand_concat_distrib x z y u)

kit_rewrite bv_and_concat_pullup2 :
  pBvAnd2 (pvar 0) (pBvConcat (pvar 1) (pvar 2)) ↦
    withBvWidth 0 0 (withBvWidth 1 2
      (pBvConcat
        (pBvAnd2 (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)) (pvar 1))
        (pBvAnd2 (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0))
          (pvar 2))))
    with [gWidth 2 1]
  by
    exact sound_bv_concat_pullup2 (op := .bvand) rfl
      (fun h1 h2 x y z => bvand_concat_pullup2_dyn h1 h2 x y z)

kit_rewrite bv_and_concat_pullup3 :
  pBvAnd2 (pBvConcat (pvar 1) (pvar 2)) (pvar 0) ↦
    withBvWidth 0 0 (withBvWidth 1 2
      (pBvConcat
        (pBvAnd2 (pvar 1) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)))
        (pBvAnd2 (pvar 2)
          (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0)))))
    with [gWidth 2 1]
  by
    exact sound_bv_concat_pullup3 (op := .bvand) rfl (fun a b => Ops.Bv.bvand_comm a b)
      (fun h1 h2 x y z => bvand_concat_pullup2_dyn h1 h2 x y z)

kit_rewrite bv_or_concat_pullup :
  pBvOr2 (pBvConcat (pvar 0) (pvar 1)) (pBvConcat (pvar 2) (pvar 3)) ↦
    pBvConcat (pBvOr2 (pvar 0) (pvar 2)) (pBvOr2 (pvar 1) (pvar 3))
  by exact sound_bv_concat_pullup1 (op := .bvor) rfl (fun x z y u => bvor_concat_distrib x z y u)

kit_rewrite bv_or_concat_pullup2 :
  pBvOr2 (pvar 0) (pBvConcat (pvar 1) (pvar 2)) ↦
    withBvWidth 0 0 (withBvWidth 1 2
      (pBvConcat
        (pBvOr2 (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)) (pvar 1))
        (pBvOr2 (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0))
          (pvar 2))))
    with [gWidth 2 1]
  by
    exact sound_bv_concat_pullup2 (op := .bvor) rfl
      (fun h1 h2 x y z => bvor_concat_pullup2_dyn h1 h2 x y z)

kit_rewrite bv_or_concat_pullup3 :
  pBvOr2 (pBvConcat (pvar 1) (pvar 2)) (pvar 0) ↦
    withBvWidth 0 0 (withBvWidth 1 2
      (pBvConcat
        (pBvOr2 (pvar 1) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)))
        (pBvOr2 (pvar 2)
          (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0)))))
    with [gWidth 2 1]
  by
    exact sound_bv_concat_pullup3 (op := .bvor) rfl (fun a b => Ops.Bv.bvor_comm a b)
      (fun h1 h2 x y z => bvor_concat_pullup2_dyn h1 h2 x y z)

kit_rewrite bv_xor_concat_pullup :
  pBvXor2 (pBvConcat (pvar 0) (pvar 1)) (pBvConcat (pvar 2) (pvar 3)) ↦
    pBvConcat (pBvXor2 (pvar 0) (pvar 2)) (pBvXor2 (pvar 1) (pvar 3))
  by exact sound_bv_concat_pullup1 (op := .bvxor) rfl (fun x z y u => bvxor_concat_distrib x z y u)

kit_rewrite bv_xor_concat_pullup2 :
  pBvXor2 (pvar 0) (pBvConcat (pvar 1) (pvar 2)) ↦
    withBvWidth 0 0 (withBvWidth 1 2
      (pBvConcat
        (pBvXor2 (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)) (pvar 1))
        (pBvXor2 (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0))
          (pvar 2))))
    with [gWidth 2 1]
  by
    exact sound_bv_concat_pullup2 (op := .bvxor) rfl
      (fun h1 h2 x y z => bvxor_concat_pullup2_dyn h1 h2 x y z)

kit_rewrite bv_xor_concat_pullup3 :
  pBvXor2 (pBvConcat (pvar 1) (pvar 2)) (pvar 0) ↦
    withBvWidth 0 0 (withBvWidth 1 2
      (pBvConcat
        (pBvXor2 (pvar 1) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)))
        (pBvXor2 (pvar 2)
          (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0)))))
    with [gWidth 2 1]
  by
    exact sound_bv_concat_pullup3 (op := .bvxor) rfl (fun a b => Ops.Bv.bvxor_comm a b)
      (fun h1 h2 x y z => bvxor_concat_pullup2_dyn h1 h2 x y z)

/-- All 36 named verified rules in `BvBitwise`. -/
def bvBitwiseNamedRules : List (String × VerifiedRule) :=
  [ ("bv_nand_eliminate", toVerifiedRule bv_nand_eliminate)
  , ("bv_nor_eliminate", toVerifiedRule bv_nor_eliminate)
  , ("bv_xnor_eliminate", toVerifiedRule bv_xnor_eliminate)
  , ("bv_not_idemp", toVerifiedRule bv_not_idemp)
  , ("bv_not_zero", toVerifiedRule bv_not_zero)
  , ("bv_not_ones", toVerifiedRule bv_not_ones)
  , ("bv_commutative_and", toVerifiedRule bv_commutative_and)
  , ("bv_commutative_or", toVerifiedRule bv_commutative_or)
  , ("bv_commutative_xor", toVerifiedRule bv_commutative_xor)
  , ("bv_and_self", toVerifiedRule bv_and_self)
  , ("bv_or_self", toVerifiedRule bv_or_self)
  , ("bv_xor_duplicate", toVerifiedRule bv_xor_duplicate)
  , ("bv_and_zero", toVerifiedRule bv_and_zero)
  , ("bv_and_ones", toVerifiedRule bv_and_ones)
  , ("bv_or_zero", toVerifiedRule bv_or_zero)
  , ("bv_or_ones", toVerifiedRule bv_or_ones)
  , ("bv_xor_zero", toVerifiedRule bv_xor_zero)
  , ("bv_xor_not", toVerifiedRule bv_xor_not)
  , ("bv_not_xor", toVerifiedRule bv_not_xor)
  , ("bv_xor_ones", toVerifiedRule bv_xor_ones)
  , ("bv_and_simplify_1", toVerifiedRule bv_and_simplify_1)
  , ("bv_and_simplify_2", toVerifiedRule bv_and_simplify_2)
  , ("bv_or_simplify_1", toVerifiedRule bv_or_simplify_1)
  , ("bv_or_simplify_2", toVerifiedRule bv_or_simplify_2)
  , ("bv_xor_simplify_1", toVerifiedRule bv_xor_simplify_1)
  , ("bv_xor_simplify_2", toVerifiedRule bv_xor_simplify_2)
  , ("bv_xor_simplify_3", toVerifiedRule bv_xor_simplify_3)
  , ("bv_and_concat_pullup", toVerifiedRule bv_and_concat_pullup)
  , ("bv_and_concat_pullup2", toVerifiedRule bv_and_concat_pullup2)
  , ("bv_and_concat_pullup3", toVerifiedRule bv_and_concat_pullup3)
  , ("bv_or_concat_pullup", toVerifiedRule bv_or_concat_pullup)
  , ("bv_or_concat_pullup2", toVerifiedRule bv_or_concat_pullup2)
  , ("bv_or_concat_pullup3", toVerifiedRule bv_or_concat_pullup3)
  , ("bv_xor_concat_pullup", toVerifiedRule bv_xor_concat_pullup)
  , ("bv_xor_concat_pullup2", toVerifiedRule bv_xor_concat_pullup2)
  , ("bv_xor_concat_pullup3", toVerifiedRule bv_xor_concat_pullup3)
  ]

end

end BvBitwise

namespace BvArith

private theorem bvadd_neg_self {w : Nat} (x : BitVec w) :
    Ops.Bv.bvadd x (Ops.Bv.bvneg x) = 0#w := by
  change x + (-x) = 0#w
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem sound_bv_mult_pow2_pos :
    (mkRewriteRule
      (pBvMulV [plist 0, pbvlit 1 0, plist 1])
      (pBvConcat (pBvExtract (pnum 2) (pnumx (eLit 0)) (pBvMulV [plist 0, plist 1] true))
        (pbvlit 3 1))
      []
      [gNumv 2 2, gLitZero 3, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
        gNumEq (eAdd (eReg 2) (eAdd (eReg 1) (eLit 1))) (eReg 0), gLitPow2 1 (eReg 1)]).Sound := by
  intro tm si hg _ vL vR hL hR _
  simp only [mkRewriteRule, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hg
  rcases hg with ⟨hgn2, hgz3, hposP, hpLtW, huEqW, hpow2⟩
  rcases den_appv_bv_any (op := .bvmul) rfl hL (.inl rfl) with
    ⟨w, _, _, ⟨s0, _, rfl, hs0, dlit, _, rfl, hdlit, s1, t3, rfl, hs1, ht3⟩, hMapL, _, rfl⟩
  cases ht3; rw [List.append_nil] at hMapL
  rcases list_append_eq_map_bv hMapL with ⟨a0, r1, rfl, hs0Map, hr1⟩
  rcases list_cons_eq_map_bv hr1 with ⟨cVal, a1, rfl, rfl, hs1Map⟩
  rcases den_bvlit_bv hdlit with ⟨amt1, _, _, _, rfl, ht1, hn0⟩
  rcases den_bvconcat hR with ⟨we, wp, ex, zp, hex, hzp, rfl⟩
  rcases den_bvlit_bv hzp with ⟨amt3, _, _, _, rfl, ht3', hn1⟩
  rcases den_bvextract hex with ⟨u, lo, wr, mr, huP, hloP, hmr, hexEq⟩
  have hwe : we = u - lo + 1 := SmtSort.bv.inj (Sigma.mk.inj hexEq).1; subst hwe
  cases dynVal_bv_inj hexEq
  cases den_numx_lit_nat (by decide) hloP
  have ht2 := den_num_nat huP
  haveI : TermRegVal si 1 ⟨.bv w, _⟩ := ⟨ht1⟩
  haveI : TermRegVal si 2 ⟨.int, Int.ofNat u⟩ := ⟨ht2⟩
  haveI : TermRegVal si 3 ⟨.bv wp, _⟩ := ⟨ht3'⟩
  have hn2 := (sg_gNumv_of_int hgn2).1
  haveI : NumRegVal si.nums 0 w := ⟨hn0⟩
  haveI : NumRegVal si.nums 1 wp := ⟨hn1⟩
  haveI : NumRegVal si.nums 2 u := ⟨hn2⟩
  have hpPos : 0 < wp := sg_gNumLt hposP
  have hpLt : wp < w := sg_gNumLt hpLtW
  have huSum : u + wp + 1 = w := by have := sg_gNumEq huEqW; omega
  have hzp0 := sg_gLitZero_of_reg hgz3
  have hcPow := sg_gLitPow2_bv hpow2
  rcases den_appv_bv (op := .bvmul) rfl hmr with
    ⟨_, _, ⟨s0R, _, rfl, hs0R, s1R, tr2, rfl, hs1R, htr2⟩, hMapR, hposR, rfl⟩
  cases htr2; rw [List.append_nil] at hMapR
  rcases list_append_eq_map_bv hMapR with ⟨b0, b1, rfl, hb0Map, hb1Map⟩
  have h0 : (a0.map (fun b => (⟨.bv w, b⟩ : DynVal tm.R tm.U tm.D))) =
      b0.map (fun b => ⟨.bv wr, b⟩) := by rw [← hs0Map, den_list_eq hs0 hs0R, hb0Map]
  have h1 : (a1.map (fun b => (⟨.bv w, b⟩ : DynVal tm.R tm.U tm.D))) =
      b1.map (fun b => ⟨.bv wr, b⟩) := by rw [← hs1Map, den_list_eq hs1 hs1R, hb1Map]
  have hmain : ∀ (hwEq : w = wr),
      (⟨.bv w, bvVariadicFold .bvmul (a0 ++ BitVec.ofNat w amt1 :: a1)⟩ :
        DynVal tm.R tm.U tm.D) =
      ⟨.bv ((u - 0 + 1) + wp),
        Ops.Bv.bvconcat (Ops.Bv.bvextract u 0 (bvVariadicFold .bvmul (b0 ++ b1)))
          (BitVec.ofNat wp amt3)⟩ := by
    intro hwEq; subst hwEq
    cases map_bv_inj h0; cases map_bv_inj h1
    rw [hcPow, hzp0, bvFold_append (op := .bvmul) rfl, bvFold_cons (op := .bvmul) rfl,
      bvFold_append (op := .bvmul) rfl]; dsimp only [bvNary2Sem]
    have hrearr :
        Ops.Bv.bvmul (bvVariadicFold .bvmul a0)
          (Ops.Bv.bvmul (BitVec.ofNat w (2 ^ wp)) (bvVariadicFold .bvmul a1)) =
        Ops.Bv.bvmul (Ops.Bv.bvmul (bvVariadicFold .bvmul a0)
          (bvVariadicFold .bvmul a1)) (BitVec.ofNat w (2 ^ wp)) := by
      simp only [Ops.Bv.bvmul]
      rw [BitVec.mul_comm (BitVec.ofNat w (2 ^ wp)), ← BitVec.mul_assoc]
    rw [hrearr]
    exact bvmul_pow2_eq_concat hpPos hpLt huSum _
  cases a0 with
  | cons _ _ =>
    cases b0 with
    | nil => cases h0
    | cons _ _ =>
      simp only [List.map_cons, List.cons.injEq] at h0
      exact hmain (SmtSort.bv.inj (Sigma.mk.inj h0.1).1)
  | nil =>
    cases a1 with
    | cons _ _ =>
      cases b1 with
      | nil => cases h1
      | cons _ _ =>
        simp only [List.map_cons, List.cons.injEq] at h1
        exact hmain (SmtSort.bv.inj (Sigma.mk.inj h1.1).1)
    | nil =>
      cases b0 with
      | cons _ _ => cases h0
      | nil =>
        cases b1 with
        | cons _ _ => cases h1
        | nil =>
          have hwrPos : 0 < wr := hposR rfl
          rw [hcPow, hzp0]
          simp only [List.nil_append, bvVariadicFold, foldLeft1]
          apply dynVal_bv_eq_of_toNat (by omega)
          have hlt2 : 2 ^ wp < 2 ^ w := Nat.pow_lt_pow_right (by decide) hpLt
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Ops.Bv.bvconcat,
            BitVec.toNat_append, BitVec.toNat_zero, Nat.shiftLeft_eq, Nat.or_zero]
          simp only [Ops.Bv.bvextract, BitVec.extractLsb, BitVec.extractLsb'_toNat,
            Nat.shiftRight_zero, bitVec_ofNat_one_toNat hwrPos]
          have h1lt : 1 < 2 ^ (u - 0 + 1) := Nat.one_lt_two_pow (by omega)
          rw [Nat.mod_eq_of_lt h1lt, Nat.one_mul]

@[expose] public section

/-! ## 1. Addition, Subtraction, Negation & Multiplication (15 Rules) -/

kit_rewrite bv_commutative_add :
  pBvAdd2 (pvar 0) (pvar 1) ↦ pBvAdd2 (pvar 1) (pvar 0)
  by exact sound_bv_nary2_comm (op := .bvadd) rfl (fun x y => Ops.Bv.bvadd_comm x y)

kit_rewrite bv_commutative_mul :
  pBvMul2 (pvar 0) (pvar 1) ↦ pBvMul2 (pvar 1) (pvar 0)
  by exact sound_bv_nary2_comm (op := .bvmul) rfl (fun x y => Ops.Bv.bvmul_comm x y)

kit_rewrite bv_sub_eliminate :
  pBvSub (pvar 0) (pvar 1) ↦ pBvAdd2 (pvar 0) (pBvNeg (pvar 1))
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (Ops.Bv.bvsub_eq_add_neg _ _)

kit_rewrite bv_add_zero :
  pBvAdd2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (BitVec.add_zero _)

kit_rewrite bv_zero_add :
  pBvAdd2 (pbvlit 1 0) (pvar 0) ↦ pvar 0 with [gLitZero 1, gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (BitVec.zero_add _)

kit_rewrite bv_add_neg_self :
  pBvAdd2 (pvar 0) (pBvNeg (pvar 0)) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (bvadd_neg_self _)

kit_rewrite bv_sub_self :
  pBvSub (pvar 0) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (BitVec.sub_self _)

kit_rewrite bv_sub_zero :
  pBvSub (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvsub) rfl (fun x => BitVec.sub_zero x)

kit_rewrite bv_zero_sub :
  pBvSub (pbvlit 1 0) (pvar 0) ↦ pBvNeg (pvar 0) with [gLitZero 1, gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (BitVec.zero_sub _)

kit_rewrite bv_neg_neg :
  pBvNeg (pBvNeg (pvar 0)) ↦ pvar 0
  by kit_bv_prep; exact dynVal_eq_of_bv_eq BitVec.neg_neg

kit_rewrite bv_neg_zero :
  pBvNeg (pbvlit 0 0) ↦ bvxZero (eReg 0) with [gLitZero 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (BitVec.neg_zero _)

kit_rewrite bv_neg_add :
  pBvNeg (pBvAdd2 (pvar 0) (pvar 1)) ↦ pBvAdd2 (pBvNeg (pvar 0)) (pBvNeg (pvar 1))
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (bvneg_add_distrib _ _)

kit_rewrite bv_mul_zero :
  pBvMul2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ bvxZero (eReg 0) with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq BitVec.mul_zero

kit_rewrite bv_mul_one :
  pBvMul2 (pvar 0) (withBvWidth 0 0 (bvxVal (eLit 1) (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (BitVec.mul_one _)

kit_rewrite bv_mul_neg_one :
  pBvMul2 (pvar 0) (withBvWidth 0 0 (bvxOnes (eReg 0))) ↦ pBvNeg (pvar 0) with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (bvmul_allOnes_eq_neg _)

/-! ## 2. Division, Remainder, Modulo & Pow2 Optimizations (12 Rules) -/

kit_rewrite bv_udiv_zero :
  pBvUdiv (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pBvNot (bvxZero (eReg 0))
    with [gWidth 0 0]
  by
    kit_bv_prep
    exact dynVal_eq_of_bv_eq ((Ops.Bv.bvudiv_zero _).trans (bvnot_zero_eq_allOnes _).symm)

kit_rewrite bv_udiv_one :
  pBvUdiv (pvar 0) (withBvWidth 0 0 (bvxVal (eLit 1) (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (Ops.Bv.bvudiv_one _)

kit_rewrite bv_urem_zero :
  pBvUrem (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvurem) rfl (fun x => Ops.Bv.bvurem_zero x)

kit_rewrite bv_urem_one :
  pBvUrem (pvar 0) (withBvWidth 0 0 (bvxVal (eLit 1) (eReg 0))) ↦ bvxZero (eReg 0)
    with [gWidth 0 0]
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (Ops.Bv.bvurem_one _)

kit_rewrite bv_urem_self :
  pBvUrem (pvar 0) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    kit_bv_prep
    exact dynVal_eq_of_bv_eq (by apply BitVec.eq_of_toNat_eq; simp [Ops.Bv.bvurem])

kit_rewrite bv_srem_zero :
  pBvSrem (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvsrem) rfl (fun x => Ops.Bv.bvsrem_zero x)

kit_rewrite bv_smod_zero :
  pBvSmod (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvsmod) rfl (fun x => Ops.Bv.bvsmod_zero x)

kit_rewrite bv_udiv_pow2_not_one :
  pBvUdiv (pvar 0) (pbvlit 1 0) ↦
    pBvConcat (pbvlit 2 1)
      (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0))
    with [gWidth 0 0, gLitZero 2, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
      gLitPow2 1 (eReg 1)]
  by kit_bv_prep; apply bvudiv_pow2_eq_concat <;> assumption

kit_rewrite bv_urem_pow2_not_one :
  pBvUrem (pvar 0) (pbvlit 1 0) ↦
    pBvConcat (pbvlit 2 1)
      (pBvExtract (pnumx (eSub (eSub (eReg 0) (eReg 1)) (eLit 1))) (pnumx (eLit 0)) (pvar 0))
    with [gWidth 0 0, gLitZero 2, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
      gLitPow2 1 (eSub (eReg 0) (eReg 1))]
  by kit_bv_prep; apply bvurem_pow2_eq_concat <;> assumption

kit_rewrite bv_mult_pow2_1 :
  pBvMulV [plist 0, pbvlit 1 0, plist 1] ↦
    pBvConcat (pBvExtract (pnum 2) (pnumx (eLit 0)) (pBvMulV [plist 0, plist 1] true)) (pbvlit 3 1)
    with [gNumv 2 2, gLitZero 3, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
      gNumEq (eAdd (eReg 2) (eAdd (eReg 1) (eLit 1))) (eReg 0), gLitPow2 1 (eReg 1)]
  by exact sound_bv_mult_pow2_pos

kit_rewrite bv_mult_pow2_2 :
  [pEq (pvar 1) (bvxNegPow2 (eReg 1) (eReg 0))] ⊢
  pBvMulV [plist 0, pvar 0, plist 1, pbvlit 1 0, plist 2] ↦
    pBvConcat
      (pBvExtract (pnum 2) (pnumx (eLit 0))
        (pBvNeg (pBvMulV [plist 0, pvar 0, plist 1, plist 2] true)))
      (pbvlit 3 1)
    with [gNumv 2 2, gLitZero 3, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
      gNumEq (eAdd (eReg 2) (eAdd (eReg 1) (eLit 1))) (eReg 0)]
  by exact sound_bv_mult_pow2_neg_inner

kit_rewrite bv_mult_pow2_2b :
  [pEq (pvar 1) (bvxNegPow2 (eReg 1) (eReg 0))] ⊢
  pBvMulV [plist 0, pvar 0, plist 1, pbvlit 1 0, plist 2] ↦
    pBvNeg (pBvConcat
      (pBvExtract (pnum 2) (pnumx (eLit 0))
        (pBvMulV [plist 0, pvar 0, plist 1, plist 2] true))
      (pbvlit 3 1))
    with [gNumv 2 2, gLitZero 3, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
      gNumEq (eAdd (eReg 2) (eAdd (eReg 1) (eLit 1))) (eReg 0)]
  by exact sound_bv_mult_pow2_neg_outer

/-! ## 3. Overflow & Signed Division/Remainder/Modulo Eliminations (9 Rules) -/

kit_rewrite bv_nego_eliminate :
  pBvNego (pvar 0) ↦ withBvWidth 0 0 (pEq (pvar 0) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 0)))
  by kit_bv_prep; apply dynVal_eq_of_bool_iff; apply bvnego_iff_eq_pow2; omega

kit_rewrite bv_uaddo_eliminate :
  papp .bvuaddo [pvar 0, pvar 1] ↦
    withBvWidth 0 0 (pEq
      (pBvExtract (pnumx (eReg 0)) (pnumx (eReg 0))
        (pBvAdd2 (pBvConcat (bvxVal (eLit 0) (eLit 1)) (pvar 0))
          (pBvConcat (bvxVal (eLit 0) (eLit 1)) (pvar 1))))
      (bvxVal (eLit 1) (eLit 1)))
  by kit_bv_prep; exact dynVal_eq_of_bool_iff (bvuaddo_iff_extract _ _)

kit_rewrite bv_saddo_eliminate :
  papp .bvsaddo [pvar 0, pvar 1] ↦
    withBvWidth 0 0 (pAnd2
      (pEq (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 1)))
      (pNot (pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1)))
          (pBvAdd2 (pvar 0) (pvar 1))))))
  by
    kit_bv_prep; apply dynVal_eq_of_bool_iff
    rw [bvsaddo_iff_msb (by omega), bvextract_msb_eq_iff (by omega),
      bvextract_msb_eq_iff (by omega)]

kit_rewrite bv_usubo_eliminate :
  papp .bvusubo [pvar 0, pvar 1] ↦ pBvUlt (pvar 0) (pvar 1)
  by kit_bv_prep; exact dynVal_eq_of_bool_iff (bvusubo_iff_bvult _ _)

kit_rewrite bv_ssubo_eliminate :
  papp .bvssubo [pvar 0, pvar 1] ↦
    withBvWidth 0 0 (pAnd2
      (pNot (pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 1))))
      (pNot (pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1)))
          (pBvSub (pvar 0) (pvar 1))))))
  by
    kit_bv_prep; apply dynVal_eq_of_bool_iff
    rw [bvssubo_iff_msb (by omega), bvextract_msb_eq_iff (by omega),
      bvextract_msb_eq_iff (by omega)]

kit_rewrite bv_sdivo_eliminate :
  papp .bvsdivo [pvar 0, pvar 1] ↦
    withBvWidth 0 0 (pAnd2
      (pEq (pvar 0) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 0)))
      (pEq (pvar 1) (bvxOnes (eReg 0))))
  by kit_bv_prep; apply dynVal_eq_of_bool_iff; apply bvsdivo_iff_eq; omega

kit_rewrite bv_sdiv_eliminate :
  pBvSdiv (pvar 0) (pvar 1) ↦
    withBvWidth 0 0 (
      let mx := pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
        (bvxVal (eLit 1) (eLit 1))
      let my := pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 1))
        (bvxVal (eLit 1) (eLit 1))
      pIte (pAnd2 (pNot mx) (pNot my)) (pBvUdiv (pvar 0) (pvar 1))
        (pIte (pAnd2 mx (pNot my)) (pBvNeg (pBvUdiv (pBvNeg (pvar 0)) (pvar 1)))
          (pIte (pAnd2 (pNot mx) my) (pBvNeg (pBvUdiv (pvar 0) (pBvNeg (pvar 1))))
            (pBvUdiv (pBvNeg (pvar 0)) (pBvNeg (pvar 1))))))
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (bvsdiv_eq_ite_bvudiv _ _)

kit_rewrite bv_srem_eliminate :
  pBvSrem (pvar 0) (pvar 1) ↦
    withBvWidth 0 0 (
      let mx := pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
        (bvxVal (eLit 1) (eLit 1))
      let my := pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 1))
        (bvxVal (eLit 1) (eLit 1))
      pIte (pAnd2 (pNot mx) (pNot my)) (pBvUrem (pvar 0) (pvar 1))
        (pIte (pAnd2 mx (pNot my)) (pBvNeg (pBvUrem (pBvNeg (pvar 0)) (pvar 1)))
          (pIte (pAnd2 (pNot mx) my) (pBvUrem (pvar 0) (pBvNeg (pvar 1)))
            (pBvNeg (pBvUrem (pBvNeg (pvar 0)) (pBvNeg (pvar 1)))))))
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (bvsrem_eq_ite_bvurem _ _)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 100000 in
kit_rewrite bv_smod_eliminate :
  pBvSmod (pvar 0) (pvar 1) ↦
    withBvWidth 0 0 (
      let mx := pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
        (bvxVal (eLit 1) (eLit 1))
      let my := pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 1))
        (bvxVal (eLit 1) (eLit 1))
      let absX := pIte mx (pBvNeg (pvar 0)) (pvar 0)
      let absY := pIte my (pBvNeg (pvar 1)) (pvar 1)
      let u := pBvUrem absX absY
      pIte (pEq u (bvxZero (eReg 0))) u
        (pIte (pAnd2 (pNot mx) (pNot my)) u
          (pIte (pAnd2 mx (pNot my)) (pBvAdd2 (pBvNeg u) (pvar 1))
            (pIte (pAnd2 (pNot mx) my) (pBvAdd2 u (pvar 1))
              (pBvNeg u)))))
  by kit_bv_prep; exact dynVal_eq_of_bv_eq (bvsmod_eq_ite_bvurem _ _)

/-- All 36 named verified rules in `BvArith`. -/
def bvArithNamedRules : List (String × VerifiedRule) :=
  [ ("bv_commutative_add", toVerifiedRule bv_commutative_add)
  , ("bv_commutative_mul", toVerifiedRule bv_commutative_mul)
  , ("bv_sub_eliminate", toVerifiedRule bv_sub_eliminate)
  , ("bv_add_zero", toVerifiedRule bv_add_zero)
  , ("bv_zero_add", toVerifiedRule bv_zero_add)
  , ("bv_add_neg_self", toVerifiedRule bv_add_neg_self)
  , ("bv_sub_self", toVerifiedRule bv_sub_self)
  , ("bv_sub_zero", toVerifiedRule bv_sub_zero)
  , ("bv_zero_sub", toVerifiedRule bv_zero_sub)
  , ("bv_neg_neg", toVerifiedRule bv_neg_neg)
  , ("bv_neg_zero", toVerifiedRule bv_neg_zero)
  , ("bv_neg_add", toVerifiedRule bv_neg_add)
  , ("bv_mul_zero", toVerifiedRule bv_mul_zero)
  , ("bv_mul_one", toVerifiedRule bv_mul_one)
  , ("bv_mul_neg_one", toVerifiedRule bv_mul_neg_one)
  , ("bv_udiv_zero", toVerifiedRule bv_udiv_zero)
  , ("bv_udiv_one", toVerifiedRule bv_udiv_one)
  , ("bv_urem_zero", toVerifiedRule bv_urem_zero)
  , ("bv_urem_one", toVerifiedRule bv_urem_one)
  , ("bv_urem_self", toVerifiedRule bv_urem_self)
  , ("bv_srem_zero", toVerifiedRule bv_srem_zero)
  , ("bv_smod_zero", toVerifiedRule bv_smod_zero)
  , ("bv_udiv_pow2_not_one", toVerifiedRule bv_udiv_pow2_not_one)
  , ("bv_urem_pow2_not_one", toVerifiedRule bv_urem_pow2_not_one)
  , ("bv_mult_pow2_1", toVerifiedRule bv_mult_pow2_1)
  , ("bv_mult_pow2_2", toVerifiedRule bv_mult_pow2_2)
  , ("bv_mult_pow2_2b", toVerifiedRule bv_mult_pow2_2b)
  , ("bv_nego_eliminate", toVerifiedRule bv_nego_eliminate)
  , ("bv_uaddo_eliminate", toVerifiedRule bv_uaddo_eliminate)
  , ("bv_saddo_eliminate", toVerifiedRule bv_saddo_eliminate)
  , ("bv_usubo_eliminate", toVerifiedRule bv_usubo_eliminate)
  , ("bv_ssubo_eliminate", toVerifiedRule bv_ssubo_eliminate)
  , ("bv_sdivo_eliminate", toVerifiedRule bv_sdivo_eliminate)
  , ("bv_sdiv_eliminate", toVerifiedRule bv_sdiv_eliminate)
  , ("bv_srem_eliminate", toVerifiedRule bv_srem_eliminate)
  , ("bv_smod_eliminate", toVerifiedRule bv_smod_eliminate)
  ]

end

end BvArith

namespace BvShift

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

end BvShift

namespace BvExtract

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

end BvExtract

@[expose] public section

/-- All 171 named, kernel-verified BitVec RARE rules in deterministic order. -/
def bvNamedRules : List (String × VerifiedRule) :=
  BvBasic.bvBasicNamedRules ++ BvBitwise.bvBitwiseNamedRules ++
    BvArith.bvArithNamedRules ++ BvShift.bvShiftNamedRules ++
    BvExtract.bvExtractNamedRules

/-- All 171 kernel-verified BitVec `VerifiedRule` entries. -/
def bvVerifiedRules : List VerifiedRule :=
  bvNamedRules.map Prod.snd

/-- Total number of kernel-verified BitVec RARE rules (171). -/
def bvRuleCount : Nat :=
  bvVerifiedRules.length

theorem bvRuleCount_eq : bvRuleCount = 171 := by
  rfl

/-- Lookup a verified BitVec RARE rule by its canonical cvc5 / CPC name. -/
def bvRuleByName? (name : String) : Option VerifiedRule :=
  (bvNamedRules.find? (fun p => p.1 == name)).map Prod.snd

/-- Lookup the 0-based ROM rule index of a BitVec RARE rule by name. -/
def bvRuleIndex? (name : String) : Option Nat :=
  bvNamedRules.findIdx? (fun p => p.1 == name)

/-- Encoded `"CPCR"` bytecode ROM for all 171 verified BitVec RARE rules. -/
def bvRomBytes? : Option ByteArray :=
  encodeVerifiedRom bvVerifiedRules

/-- Any `"CPCR"` ROM produced by `bvRomBytes?` is semantically sound (`<= std3`). -/
theorem bvRom_encode_sound {rom : ByteArray} (h : bvRomBytes? = some rom) :
    SemRomSound rom :=
  encodeVerifiedRom_sound h

/-- The 5 cvc5 1.3.2 BitVec `Rewrites.eo` rules explicitly deferred from PR 2.6. -/
def bvDeferredRules : List (String × String) := [
  ("bv_redand_eliminate", "Awaits NodeOp.bvredand opcode in Wire/Opcodes.lean"),
  ("bv_redor_eliminate", "Awaits NodeOp.bvredor opcode in Wire/Opcodes.lean"),
  ("bv_extract_mult_leading_bit", "Deferred to Phase 3 PR 3.8"),
  ("bv_mult_slt_mult_1", "Deferred to Phase 3 PR 3.8"),
  ("bv_mult_slt_mult_2", "Deferred to Phase 3 PR 3.8")
]

end

end LeanQbe.T.Examples.Cpc.Rare.Lib
