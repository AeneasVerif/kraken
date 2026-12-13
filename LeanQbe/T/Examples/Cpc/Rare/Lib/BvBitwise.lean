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
# BitVec RARE Rewrite Library: Bitwise, Variadic Simplification & Concat Pullup (`BvBitwise`)

36 kernel-verified (`<= std3`, width-polymorphic) BitVec RARE rewrite rules covering:
- `bvnand`/`bvnor`/`bvxnor` eliminations, `bvnot` involution & constant complements (6 rules),
- Commutativity, idempotence, zero/allOnes identities, and `bv_xor_not` (12 rules),
- Variadic `bvand`/`bvor`/`bvxor` simplifications (`bv_not_xor`, `bv_xor_ones`,
  `bv_{and,or}_simplify_{1,2}`, `bv_xor_simplify_{1,2,3}`, 9 rules),
- Bitwise-over-concat pullups (`bv_{and,or,xor}_concat_pullup{,2,3}`, 9 rules).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.BvBitwise

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvRareKit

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

end LeanQbe.T.Examples.Cpc.Rare.Lib.BvBitwise
