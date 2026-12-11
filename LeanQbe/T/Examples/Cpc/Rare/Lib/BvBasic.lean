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
# BitVec RARE Rewrite Library: Basic Comparisons, Equality, 1-Bit ITE & Conversions (`BvBasic`)

51 kernel-verified (`<= std3`, width-polymorphic) BitVec RARE rewrite rules covering:
- `bvcomp` elimination, commutativity, and reflexivity (3 rules),
- Signed/unsigned order eliminations, negations, and reflexivity (18 rules),
- Boundary comparisons against `0`, `1`, `allOnes`, `+ 1`, and `bvurem` (9 rules),
- Complement/XOR equality solving (`bv_not_neq`, `bv_eq_not_solve`, `bv_eq_xor_solve`, 3 rules),
- 1-bit `bvite` simplifications and branch merging (`bv_ite_*`, 12 rules),
- `ArithBvConv` (`uf_bv2nat_int2bv*`, `uf_int2bv_bv{ult,ule}_equiv`, `uf_bv2nat_geq_elim`, 6 rules).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.BvBasic

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvRareKit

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
      simp [bvCmpSem, Ops.Bv.bvsle_iff]

kit_rewrite bv_sgt_self :
  pBvSgt (pvar 0) (pvar 0) ↦ pFalse
  by
    exact sound_bv_cmp_refl_false (op := .bvsgt) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvsgt_iff]

kit_rewrite bv_sge_self :
  pBvSge (pvar 0) (pvar 0) ↦ pTrue
  by
    exact sound_bv_cmp_refl_true (op := .bvsge) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvsge_iff]

kit_rewrite bv_ult_self :
  pBvUlt (pvar 0) (pvar 0) ↦ pFalse
  by
    exact sound_bv_cmp_refl_false (op := .bvult) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvult_iff]

kit_rewrite bv_ule_self :
  pBvUle (pvar 0) (pvar 0) ↦ pTrue
  by
    exact sound_bv_cmp_refl_true (op := .bvule) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvule_iff]

kit_rewrite bv_ugt_self :
  pBvUgt (pvar 0) (pvar 0) ↦ pFalse
  by
    exact sound_bv_cmp_refl_false (op := .bvugt) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvugt_iff]

kit_rewrite bv_uge_self :
  pBvUge (pvar 0) (pvar 0) ↦ pTrue
  by
    exact sound_bv_cmp_refl_true (op := .bvuge) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvuge_iff]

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

end LeanQbe.T.Examples.Cpc.Rare.Lib.BvBasic
