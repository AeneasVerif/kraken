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
# BitVec RARE Rewrite Library: Arithmetic, Division, Pow2 & Overflow (`BvArith`)

36 kernel-verified (`<= std3`, width-polymorphic) BitVec RARE rewrite rules covering:
- Addition, subtraction, negation, and multiplication identities (15 rules),
- Unsigned/signed division, remainder, modulo by `0`/`1`/self and pow2 optimizations (12 rules),
- SMT-LIB 2.7 overflow predicate eliminations (`bvnego`, `bvuaddo`, `bvsaddo`, `bvusubo`,
  `bvssubo`, `bvsdivo`) and signed div/rem/mod eliminations (`bvsdiv`, `bvsrem`, `bvsmod`, 9 rules).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.BvArith

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvRareKit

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

end LeanQbe.T.Examples.Cpc.Rare.Lib.BvArith
