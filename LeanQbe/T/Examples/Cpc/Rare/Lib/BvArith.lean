/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Dsl
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack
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
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack

@[expose] public section

/-! ## 1. Addition, Subtraction, Negation & Multiplication (15 Rules) -/

rare_rewrite bv_commutative_add :
  pBvAdd2 (pvar 0) (pvar 1) ↦ pBvAdd2 (pvar 1) (pvar 0)
  by exact sound_bv_nary2_comm (op := .bvadd) rfl (fun x y => Ops.Bv.bvadd_comm x y)

rare_rewrite bv_commutative_mul :
  pBvMul2 (pvar 0) (pvar 1) ↦ pBvMul2 (pvar 1) (pvar 0)
  by exact sound_bv_nary2_comm (op := .bvmul) rfl (fun x y => Ops.Bv.bvmul_comm x y)

rare_rewrite bv_sub_eliminate :
  pBvSub (pvar 0) (pvar 1) ↦ pBvAdd2 (pvar 0) (pBvNeg (pvar 1))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_bin (op := .bvsub) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_bv_nary2 (op := .bvadd) rfl hR with ⟨w1, x1, ny, hx1, hny, rfl⟩
    rcases den_var_bv_eq hx hx1 with ⟨rfl, rfl⟩
    rcases den_bvneg hny with ⟨w2, y2, hy2, hnyEq⟩
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hnyEq).1; subst hw2
    have hnyVal : ny = Ops.Bv.bvneg y2 := dynVal_bv_inj hnyEq; subst hnyVal
    have hyEq : y2 = y := den_var_bv_same hy2 hy; subst hyEq
    exact dynVal_eq_of_bv_eq (Ops.Bv.bvsub_eq_add_neg x y2)

rare_rewrite bv_add_zero :
  pBvAdd2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_nary2 (op := .bvadd) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨_, hz⟩
    rcases den_bvx_zero hz with ⟨w0, _, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hy0 : y = 0#w := dynVal_bv_inj hyEq; subst hy0
    rw [den_var_eq hR hx]
    exact dynVal_eq_of_bv_eq (BitVec.add_zero x)

rare_rewrite bv_zero_add :
  pBvAdd2 (pbvlit 1 0) (pvar 0) ↦ pvar 0 with [gLitZero 1, gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hgz : SemGuardHolds tm si (gLitZero 1) := hg _ (List.mem_cons_self ..)
    rcases den_bv_nary2 (op := .bvadd) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_bvlit hx with ⟨w1, z, _, _, _, _, hxEq, ht1, _⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hxEq).1; subst hw1
    have hxVal : x = BitVec.ofNat w z.toNat := dynVal_bv_inj hxEq; subst hxVal
    rcases hgz with ⟨dv, w2, z2, ht1', hlit, hpred⟩
    have hdv := den_var_eq ht1' ht1
    have hz0 : z2 = 0 := by simpa [evalLitPred] using hpred
    subst hz0
    rcases hlit with ⟨_, h0⟩ | ⟨_, _, _, hbv⟩
    · rw [hdv] at h0; cases (Sigma.mk.inj h0).1
    · rw [hdv] at hbv
      have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbv).1; subst hw2
      have hx0 : BitVec.ofNat w z.toNat = 0#w := dynVal_bv_inj hbv
      rw [hx0, den_var_eq hR hy]
      exact dynVal_eq_of_bv_eq (BitVec.zero_add y)

rare_rewrite bv_add_neg_self :
  pBvAdd2 (pvar 0) (pBvNeg (pvar 0)) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_nary2 (op := .bvadd) rfl hL with ⟨w, x, nx, hx, hnx, rfl⟩
    rcases den_bvneg hnx with ⟨w1, x1, hx1, hnxEq⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hnxEq).1; subst hw1
    have hnxVal : nx = Ops.Bv.bvneg x1 := dynVal_bv_inj hnxEq; subst hnxVal
    have hxEq : x1 = x := den_var_bv_same hx1 hx; subst hxEq
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, _, _⟩, hR'⟩
    rcases den_bvx_zero hR' with ⟨wR, heR, _, rfl⟩
    have hwR : wR = w0 := den_num_eq (evalExpr_eReg_mp heR).2.1 hn0; subst hwR
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    exact dynVal_eq_of_bv_eq (by
      change x1 + (-x1) = 0#_
      rw [← BitVec.sub_eq_add_neg, BitVec.sub_self])

rare_rewrite bv_sub_self :
  pBvSub (pvar 0) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_bin (op := .bvsub) rfl hL with ⟨w, x1, x2, hx1, hx2, rfl⟩
    have hxEq : x1 = x2 := den_var_bv_same hx1 hx2; subst hxEq
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, _, _⟩, hR'⟩
    rcases den_bvx_zero hR' with ⟨wR, heR, _, rfl⟩
    have hwR : wR = w0 := den_num_eq (evalExpr_eReg_mp heR).2.1 hn0; subst hwR
    rcases den_var_bv_eq hx1 hx0 with ⟨rfl, rfl⟩
    exact dynVal_eq_of_bv_eq (BitVec.sub_self x1)

rare_rewrite bv_sub_zero :
  pBvSub (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvsub) rfl (fun x => BitVec.sub_zero x)

rare_rewrite bv_zero_sub :
  pBvSub (pbvlit 1 0) (pvar 0) ↦ pBvNeg (pvar 0) with [gLitZero 1, gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hgz : SemGuardHolds tm si (gLitZero 1) := hg _ (List.mem_cons_self ..)
    rcases den_bv_bin (op := .bvsub) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_bvlit hx with ⟨w1, z, _, _, _, _, hxEq, ht1, _⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hxEq).1; subst hw1
    have hxVal : x = BitVec.ofNat w z.toNat := dynVal_bv_inj hxEq; subst hxVal
    rcases hgz with ⟨dv, w2, z2, ht1', hlit, hpred⟩
    have hdv := den_var_eq ht1' ht1
    have hz0 : z2 = 0 := by simpa [evalLitPred] using hpred
    subst hz0
    rcases hlit with ⟨_, h0⟩ | ⟨_, _, _, hbv⟩
    · rw [hdv] at h0; cases (Sigma.mk.inj h0).1
    · rw [hdv] at hbv
      have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbv).1; subst hw2
      have hx0 : BitVec.ofNat w z.toNat = 0#w := dynVal_bv_inj hbv
      rcases den_bvneg hR with ⟨wR, yR, hyR, rfl⟩
      rcases den_var_bv_eq hy hyR with ⟨rfl, rfl⟩
      rw [hx0]
      exact dynVal_eq_of_bv_eq (BitVec.zero_sub y)

rare_rewrite bv_neg_neg :
  pBvNeg (pBvNeg (pvar 0)) ↦ pvar 0
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvneg hL with ⟨w, y, hy, rfl⟩
    rcases den_bvneg hy with ⟨w1, x, hx, hyEq⟩
    have hw : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hyVal : y = Ops.Bv.bvneg x := dynVal_bv_inj hyEq; subst hyVal
    rw [den_var_eq hR hx]
    exact dynVal_eq_of_bv_eq BitVec.neg_neg

rare_rewrite bv_neg_zero :
  pBvNeg (pbvlit 0 0) ↦ bvxZero (eReg 0) with [gLitZero 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hgz : SemGuardHolds tm si (gLitZero 0) := hg _ (List.mem_cons_self ..)
    rcases den_bvneg hL with ⟨w, x, hx, rfl⟩
    rcases den_bvlit hx with ⟨w1, z, _, _, _, _, hxEq, ht0, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hxEq).1; subst hw1
    have hxVal : x = BitVec.ofNat w z.toNat := dynVal_bv_inj hxEq; subst hxVal
    rcases hgz with ⟨dv, w2, z2, ht0', hlit, hpred⟩
    have hdv := den_var_eq ht0' ht0
    have hz0 : z2 = 0 := by simpa [evalLitPred] using hpred
    subst hz0
    rcases hlit with ⟨_, h0⟩ | ⟨_, _, _, hbv⟩
    · rw [hdv] at h0; cases (Sigma.mk.inj h0).1
    · rw [hdv] at hbv
      have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbv).1; subst hw2
      have hx0 : BitVec.ofNat w z.toNat = 0#w := dynVal_bv_inj hbv
      rcases den_bvx_zero hR with ⟨wR, heR, _, rfl⟩
      have hwR : wR = w := den_num_eq (evalExpr_eReg_mp heR).2.1 hn0; subst hwR
      rw [hx0]
      exact dynVal_eq_of_bv_eq (BitVec.neg_zero wR)

rare_rewrite bv_neg_add :
  pBvNeg (pBvAdd2 (pvar 0) (pvar 1)) ↦ pBvAdd2 (pBvNeg (pvar 0)) (pBvNeg (pvar 1))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvneg hL with ⟨w, s, hs, rfl⟩
    rcases den_bv_nary2 (op := .bvadd) rfl hs with ⟨w1, x, y, hx, hy, hsEq⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hsEq).1; subst hw1
    have hsVal : s = Ops.Bv.bvadd x y := dynVal_bv_inj hsEq; subst hsVal
    rcases den_bv_nary2 (op := .bvadd) rfl hR with ⟨w2, nx, ny, hnx, hny, rfl⟩
    rcases den_bvneg hnx with ⟨w3, x3, hx3, hnxEq⟩
    have hw3 : w2 = w3 := SmtSort.bv.inj (Sigma.mk.inj hnxEq).1; subst hw3
    have hnxVal : nx = Ops.Bv.bvneg x3 := dynVal_bv_inj hnxEq; subst hnxVal
    rcases den_bvneg hny with ⟨w4, y4, hy4, hnyEq⟩
    have hw4 : w2 = w4 := SmtSort.bv.inj (Sigma.mk.inj hnyEq).1; subst hw4
    have hnyVal : ny = Ops.Bv.bvneg y4 := dynVal_bv_inj hnyEq; subst hnyVal
    rcases den_var_bv_eq hx hx3 with ⟨rfl, rfl⟩
    have hyEq : y4 = y := den_var_bv_same hy4 hy; subst hyEq
    exact dynVal_eq_of_bv_eq (bvneg_add_distrib x y4)

rare_rewrite bv_mul_zero :
  pBvMul2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ bvxZero (eReg 0) with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_nary2 (op := .bvmul) rfl hL with ⟨w, x, y, _, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨⟨_, _, _, hn0, _, _⟩, hz⟩
    rcases den_bvx_zero hz with ⟨w0, he0, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hy0 : y = 0#w := dynVal_bv_inj hyEq; subst hy0
    have hw0 := den_num_eq (evalExpr_eReg_mp he0).2.1 hn0
    rcases den_bvx_zero hR with ⟨wR, heR, _, rfl⟩
    have hwR : wR = w := (den_num_eq (evalExpr_eReg_mp heR).2.1 hn0).trans hw0.symm; subst hwR
    exact dynVal_eq_of_bv_eq BitVec.mul_zero

rare_rewrite bv_mul_one :
  pBvMul2 (pvar 0) (withBvWidth 0 0 (bvxVal (eLit 1) (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_nary2 (op := .bvmul) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨_, hv⟩
    rcases den_bvx_val hv with ⟨w0, n, _, _, he1, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hn : n = 1 := evalExpr_eLit_mp (by decide) he1; subst hn
    have hy1 : y = 1#w := dynVal_bv_inj hyEq; subst hy1
    rw [den_var_eq hR hx]
    exact dynVal_eq_of_bv_eq (BitVec.mul_one x)

rare_rewrite bv_mul_neg_one :
  pBvMul2 (pvar 0) (withBvWidth 0 0 (bvxOnes (eReg 0))) ↦ pBvNeg (pvar 0) with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_nary2 (op := .bvmul) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨_, ho⟩
    rcases den_bvx_ones ho with ⟨w0, _, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hy1 : y = BitVec.allOnes w := dynVal_bv_inj hyEq; subst hy1
    rcases den_bvneg hR with ⟨wR, xR, hxR, rfl⟩
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    exact dynVal_eq_of_bv_eq (bvmul_allOnes_eq_neg x)

/-! ## 2. Division, Remainder, Modulo & Pow2 Optimizations (12 Rules) -/

rare_rewrite bv_udiv_zero :
  pBvUdiv (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pBvNot (bvxZero (eReg 0))
    with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_bin (op := .bvudiv) rfl hL with ⟨w, x, y, _, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨⟨_, _, _, hn0, _, _⟩, hz⟩
    rcases den_bvx_zero hz with ⟨w0, he0, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hy0 : y = 0#w := dynVal_bv_inj hyEq; subst hy0
    have hw0 := den_num_eq (evalExpr_eReg_mp he0).2.1 hn0
    rcases den_bvnot hR with ⟨wR, zR, hzR, rfl⟩
    rcases den_bvx_zero hzR with ⟨w2, he2, _, hzEq⟩
    have hw2 : wR = w2 := SmtSort.bv.inj (Sigma.mk.inj hzEq).1; subst hw2
    have hz0 : zR = 0#wR := dynVal_bv_inj hzEq; subst hz0
    have hwR : wR = w := (den_num_eq (evalExpr_eReg_mp he2).2.1 hn0).trans hw0.symm; subst hwR
    exact dynVal_eq_of_bv_eq ((Ops.Bv.bvudiv_zero x).trans (bvnot_zero_eq_allOnes wR).symm)

rare_rewrite bv_udiv_one :
  pBvUdiv (pvar 0) (withBvWidth 0 0 (bvxVal (eLit 1) (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_bin (op := .bvudiv) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨_, hv⟩
    rcases den_bvx_val hv with ⟨w0, n, _, _, he1, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hn : n = 1 := evalExpr_eLit_mp (by decide) he1; subst hn
    have hy1 : y = 1#w := dynVal_bv_inj hyEq; subst hy1
    rw [den_var_eq hR hx]
    exact dynVal_eq_of_bv_eq (Ops.Bv.bvudiv_one x)

rare_rewrite bv_urem_zero :
  pBvUrem (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvurem) rfl (fun x => Ops.Bv.bvurem_zero x)

rare_rewrite bv_urem_one :
  pBvUrem (pvar 0) (withBvWidth 0 0 (bvxVal (eLit 1) (eReg 0))) ↦ bvxZero (eReg 0)
    with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_bin (op := .bvurem) rfl hL with ⟨w, x, y, _, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨⟨_, _, _, hn0, _, _⟩, hv⟩
    rcases den_bvx_val hv with ⟨w0, n, he0, _, he1, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hn : n = 1 := evalExpr_eLit_mp (by decide) he1; subst hn
    have hy1 : y = 1#w := dynVal_bv_inj hyEq; subst hy1
    have hw0 := den_num_eq (evalExpr_eReg_mp he0).2.1 hn0
    rcases den_bvx_zero hR with ⟨wR, heR, _, rfl⟩
    have hwR : wR = w := (den_num_eq (evalExpr_eReg_mp heR).2.1 hn0).trans hw0.symm; subst hwR
    exact dynVal_eq_of_bv_eq (Ops.Bv.bvurem_one x)

rare_rewrite bv_urem_self :
  pBvUrem (pvar 0) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_bin (op := .bvurem) rfl hL with ⟨w, x1, x2, hx1, hx2, rfl⟩
    have hxEq : x1 = x2 := den_var_bv_same hx1 hx2; subst hxEq
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, _, _⟩, hR'⟩
    rcases den_bvx_zero hR' with ⟨wR, heR, _, rfl⟩
    have hwR : wR = w0 := den_num_eq (evalExpr_eReg_mp heR).2.1 hn0; subst hwR
    rcases den_var_bv_eq hx1 hx0 with ⟨rfl, rfl⟩
    exact dynVal_eq_of_bv_eq (by apply BitVec.eq_of_toNat_eq; simp [bvBinSem, Ops.Bv.bvurem])

rare_rewrite bv_srem_zero :
  pBvSrem (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvsrem) rfl (fun x => Ops.Bv.bvsrem_zero x)

rare_rewrite bv_smod_zero :
  pBvSmod (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvsmod) rfl (fun x => Ops.Bv.bvsmod_zero x)

rare_rewrite bv_udiv_pow2_not_one :
  pBvUdiv (pvar 0) (pbvlit 1 0) ↦
    pBvConcat (pbvlit 2 1)
      (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0))
    with [gWidth 0 0, gLitZero 2, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
      gLitPow2 1 (eReg 1)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgz2 : SemGuardHolds tm si (gLitZero 2) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hposP : SemGuardHolds tm si (gNumLt (eLit 0) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hpLtW : SemGuardHolds tm si (gNumLt (eReg 1) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have hpow2 : SemGuardHolds tm si (gLitPow2 1 (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    rcases den_bv_bin (op := .bvudiv) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_bvlit hy with ⟨w1, z1, _, _, _, _, hyEq, ht1, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw1
    have hyVal : y = BitVec.ofNat w z1.toNat := dynVal_bv_inj hyEq; subst hyVal
    rcases den_bvconcat hR with ⟨wp, we, zp, ex, hzp, hex, rfl⟩
    rcases den_bvlit hzp with ⟨wp', zpI, _, _, _, _, hzpEq, ht2, hn1⟩
    have hwp : wp = wp' := SmtSort.bv.inj (Sigma.mk.inj hzpEq).1; subst hwp
    have hzpVal : zp = BitVec.ofNat wp zpI.toNat := dynVal_bv_inj hzpEq; subst hzpVal
    rcases hgz2 with ⟨dv2, w2, z2, ht2', hlit2, hpred2⟩
    have hdv2 := den_var_eq ht2' ht2
    have hz2 : z2 = 0 := by simpa [evalLitPred] using hpred2
    subst hz2
    rcases hlit2 with ⟨_, h0⟩ | ⟨_, _, _, hbv2⟩
    · rw [hdv2] at h0; cases (Sigma.mk.inj h0).1
    · rw [hdv2] at hbv2
      have hw2 : wp = w2 := SmtSort.bv.inj (Sigma.mk.inj hbv2).1; subst hw2
      have hzp0 : BitVec.ofNat wp zpI.toNat = 0#wp := dynVal_bv_inj hbv2
      rcases hposP with ⟨v0, vp, he0, hep, hrelP⟩
      have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst hv0
      have hvp : vp = wp := den_num_eq (evalExpr_eReg_mp hep).2.1 hn1; subst vp
      have hpPos : 0 < wp := of_decide_eq_true hrelP
      rcases hpLtW with ⟨vp2, vw2, hep2, hew2, hrelPW⟩
      have hvp2 : vp2 = wp := den_num_eq (evalExpr_eReg_mp hep2).2.1 hn1; subst vp2
      have hvw2 : vw2 = w := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
      have hpLt : wp < w := of_decide_eq_true hrelPW
      rcases hpow2 with ⟨dv1, w1', z1', ht1', hlit1, hpred1⟩
      have hdv1 := den_var_eq ht1' ht1
      rcases hlit1 with ⟨hw10, h0⟩ | ⟨_, _, _, hbv1⟩
      · rw [hdv1] at h0; cases (Sigma.mk.inj h0).1
      · rw [hdv1] at hbv1
        have hw1' : w = w1' := SmtSort.bv.inj (Sigma.mk.inj hbv1).1; subst hw1'
        simp only [evalLitPred] at hpred1
        cases hek : evalExpr si.nums (eReg 1) with
        | none => rw [hek] at hpred1; cases hpred1
        | some k =>
          rw [hek] at hpred1
          have hk : k = wp := den_num_eq (evalExpr_eReg_mp hek).2.1 hn1; subst k
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred1
          have hz1' : z1' = (2 : Int) ^ wp := hpred1.2; subst hz1'
          have hyPow : BitVec.ofNat w z1.toNat = BitVec.ofNat w (2 ^ wp) :=
            (dynVal_bv_inj hbv1).trans bitVec_ofNat_pow2_eq
          rcases den_bvextract hex with ⟨hi, lo, wx, x2, hhi, hlo, hx2, hexEq⟩
          rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
          have hwe : we = hi - lo + 1 := SmtSort.bv.inj (Sigma.mk.inj hexEq).1; subst hwe
          have hexVal : ex = Ops.Bv.bvextract hi lo x := dynVal_bv_inj hexEq; subst hexVal
          rcases den_numx hhi with ⟨hiN, heSub, hhiEq⟩
          have hhiN : hi = hiN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiEq).2); subst hi
          rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) heSub with
            ⟨sa, sb, hsa, hsb, _, rfl⟩
          have hsaEq : sa = w := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn0; subst sa
          have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb
          rcases den_numx hlo with ⟨loN, heLo, hloEq⟩
          have hloN : lo = loN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hloEq).2); subst lo
          have hloEq' : loN = wp := den_num_eq (evalExpr_eReg_mp heLo).2.1 hn1; subst loN
          rw [hyPow, hzp0]
          exact bvudiv_pow2_eq_concat hpPos hpLt x

rare_rewrite bv_urem_pow2_not_one :
  pBvUrem (pvar 0) (pbvlit 1 0) ↦
    pBvConcat (pbvlit 2 1)
      (pBvExtract (pnumx (eSub (eSub (eReg 0) (eReg 1)) (eLit 1))) (pnumx (eLit 0)) (pvar 0))
    with [gWidth 0 0, gLitZero 2, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
      gLitPow2 1 (eSub (eReg 0) (eReg 1))]
  by
    intro tm si hg _ vL vR hL hR _
    have hgz2 : SemGuardHolds tm si (gLitZero 2) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hposN : SemGuardHolds tm si (gNumLt (eLit 0) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hnLtW : SemGuardHolds tm si (gNumLt (eReg 1) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have hpow2 : SemGuardHolds tm si (gLitPow2 1 (eSub (eReg 0) (eReg 1))) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    rcases den_bv_bin (op := .bvurem) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_bvlit hy with ⟨w1, z1, _, _, _, _, hyEq, ht1, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw1
    have hyVal : y = BitVec.ofNat w z1.toNat := dynVal_bv_inj hyEq; subst hyVal
    rcases den_bvconcat hR with ⟨wn, we, zn, ex, hzn, hex, rfl⟩
    rcases den_bvlit hzn with ⟨wn', znI, _, _, _, _, hznEq, ht2, hn1⟩
    have hwn : wn = wn' := SmtSort.bv.inj (Sigma.mk.inj hznEq).1; subst hwn
    have hznVal : zn = BitVec.ofNat wn znI.toNat := dynVal_bv_inj hznEq; subst hznVal
    rcases hgz2 with ⟨dv2, w2, z2, ht2', hlit2, hpred2⟩
    have hdv2 := den_var_eq ht2' ht2
    have hz2 : z2 = 0 := by simpa [evalLitPred] using hpred2
    subst hz2
    rcases hlit2 with ⟨_, h0⟩ | ⟨_, _, _, hbv2⟩
    · rw [hdv2] at h0; cases (Sigma.mk.inj h0).1
    · rw [hdv2] at hbv2
      have hw2 : wn = w2 := SmtSort.bv.inj (Sigma.mk.inj hbv2).1; subst hw2
      have hzn0 : BitVec.ofNat wn znI.toNat = 0#wn := dynVal_bv_inj hbv2
      rcases hposN with ⟨v0, vn, he0, hen, hrelN⟩
      have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst hv0
      have hvn : vn = wn := den_num_eq (evalExpr_eReg_mp hen).2.1 hn1; subst vn
      have hnPos : 0 < wn := of_decide_eq_true hrelN
      rcases hnLtW with ⟨vn2, vw2, hen2, hew2, hrelNW⟩
      have hvn2 : vn2 = wn := den_num_eq (evalExpr_eReg_mp hen2).2.1 hn1; subst vn2
      have hvw2 : vw2 = w := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
      have hnLt : wn < w := of_decide_eq_true hrelNW
      rcases hpow2 with ⟨dv1, w1', z1', ht1', hlit1, hpred1⟩
      have hdv1 := den_var_eq ht1' ht1
      rcases hlit1 with ⟨_, h0⟩ | ⟨_, _, _, hbv1⟩
      · rw [hdv1] at h0; cases (Sigma.mk.inj h0).1
      · rw [hdv1] at hbv1
        have hw1' : w = w1' := SmtSort.bv.inj (Sigma.mk.inj hbv1).1; subst hw1'
        simp only [evalLitPred] at hpred1
        cases hek : evalExpr si.nums (eSub (eReg 0) (eReg 1)) with
        | none => rw [hek] at hpred1; cases hpred1
        | some k =>
          rw [hek] at hpred1
          rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushr 1) hek with
            ⟨ka, kb, hka, hkb, _, rfl⟩
          have hkaEq : ka = w := den_num_eq (evalExpr_eReg_mp hka).2.1 hn0; subst ka
          have hkbEq : kb = wn := den_num_eq (evalExpr_eReg_mp hkb).2.1 hn1; subst kb
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred1
          have hz1' : z1' = (2 : Int) ^ (w - wn) := hpred1.2; subst hz1'
          have hyPow : BitVec.ofNat w z1.toNat = BitVec.ofNat w (2 ^ (w - wn)) :=
            (dynVal_bv_inj hbv1).trans bitVec_ofNat_pow2_eq
          rcases den_bvextract hex with ⟨hi, lo, wx, x2, hhi, hlo, hx2, hexEq⟩
          rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
          have hwe : we = hi - lo + 1 := SmtSort.bv.inj (Sigma.mk.inj hexEq).1; subst hwe
          have hexVal : ex = Ops.Bv.bvextract hi lo x := dynVal_bv_inj hexEq; subst hexVal
          have hlo0 : lo = 0 :=
            Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hlo)).2); subst lo
          rcases den_numx hhi with ⟨hiN, heSub2, hhiEq⟩
          have hhiN : hi = hiN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiEq).2); subst hi
          have hPresSub : ExprPreserves (eSub (eReg 0) (eReg 1)) :=
            exprPreserves_bin (exprPreserves_pushr 0) (exprPreserves_pushr 1) (.inr (.inl rfl))
          rcases evalExpr_sub_mp hPresSub (exprPreserves_pushi _) heSub2 with
            ⟨sa, sb, hsa, hsb, _, rfl⟩
          rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushr 1) hsa with
            ⟨sa1, sa2, hsa1, hsa2, _, rfl⟩
          have hsa1Eq : sa1 = w := den_num_eq (evalExpr_eReg_mp hsa1).2.1 hn0; subst sa1
          have hsa2Eq : sa2 = wn := den_num_eq (evalExpr_eReg_mp hsa2).2.1 hn1; subst sa2
          have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb
          rw [hyPow, hzn0]
          exact bvurem_pow2_eq_concat hnPos hnLt x

rare_rewrite bv_mult_pow2_1 :
  pBvMulV [plist 0, pbvlit 1 0, plist 1] ↦
    pBvConcat (pBvExtract (pnum 2) (pnumx (eLit 0)) (pBvMulV [plist 0, plist 1] true)) (pbvlit 3 1)
    with [gNumv 2 2, gLitZero 3, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
      gNumEq (eAdd (eReg 2) (eAdd (eReg 1) (eLit 1))) (eReg 0), gLitPow2 1 (eReg 1)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgn2 : SemGuardHolds tm si (gNumv 2 2) := hg _ (List.mem_cons_self ..)
    have hgz3 : SemGuardHolds tm si (gLitZero 3) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hposP : SemGuardHolds tm si (gNumLt (eLit 0) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hpLtW : SemGuardHolds tm si (gNumLt (eReg 1) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have huEqW : SemGuardHolds tm si (gNumEq (eAdd (eReg 2) (eAdd (eReg 1) (eLit 1))) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    have hpow2 : SemGuardHolds tm si (gLitPow2 1 (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
    rcases den_appv_bv_any (op := .bvmul) rfl hL (.inl rfl) with
      ⟨w, dvsL, xsL, hItL, hMapL, _, rfl⟩
    rcases hItL with ⟨s0, t1, rfl, hs0, hIt1⟩
    rcases hIt1 with ⟨dlit, t2, rfl, hdlit, hIt2⟩
    rcases hIt2 with ⟨s1, t3, rfl, hs1, ht3⟩
    have ht3Nil : t3 = [] := ht3; subst ht3Nil; rw [List.append_nil] at hMapL
    rcases list_append_eq_map_bv hMapL with ⟨a0, r1, rfl, hs0Map, hr1⟩
    rcases list_cons_eq_map_bv hr1 with ⟨cVal, a1, rfl, rfl, hs1Map⟩
    rcases den_bvlit hdlit with ⟨w1, z1, _, _, _, _, hcEq, ht1, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hcEq).1; subst hw1
    have hcDef : cVal = BitVec.ofNat w z1.toNat := dynVal_bv_inj hcEq; subst hcDef
    rcases den_bvconcat hR with ⟨we, wp, ex, zp, hex, hzp, rfl⟩
    rcases den_bvlit hzp with ⟨wp', zpI, _, _, _, _, hzpEq, ht3', hn1⟩
    have hwp : wp = wp' := SmtSort.bv.inj (Sigma.mk.inj hzpEq).1; subst hwp
    have hzpVal : zp = BitVec.ofNat wp zpI.toNat := dynVal_bv_inj hzpEq; subst hzpVal
    rcases hgz3 with ⟨dv3, w3, z3, ht3'', hlit3, hpred3⟩
    have hdv3 := den_var_eq ht3'' ht3'
    have hz3 : z3 = 0 := by simpa [evalLitPred] using hpred3
    subst hz3
    rcases hlit3 with ⟨_, h0⟩ | ⟨_, _, _, hbv3⟩
    · rw [hdv3] at h0; cases (Sigma.mk.inj h0).1
    · rw [hdv3] at hbv3
      have hw3 : wp = w3 := SmtSort.bv.inj (Sigma.mk.inj hbv3).1; subst hw3
      have hzp0 : BitVec.ofNat wp zpI.toNat = 0#wp := dynVal_bv_inj hbv3
      rcases hposP with ⟨v0, vp, he0, hep, hrelP⟩
      have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst hv0
      have hvp : vp = wp := den_num_eq (evalExpr_eReg_mp hep).2.1 hn1; subst vp
      have hpPos : 0 < wp := of_decide_eq_true hrelP
      rcases hpLtW with ⟨vp2, vw2, hep2, hew2, hrelPW⟩
      have hvp2 : vp2 = wp := den_num_eq (evalExpr_eReg_mp hep2).2.1 hn1; subst vp2
      have hvw2 : vw2 = w := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
      have hpLt : wp < w := of_decide_eq_true hrelPW
      rcases den_bvextract hex with ⟨u, lo, wr, mr, huP, hloP, hmr, hexEq⟩
      have hwe : we = u - lo + 1 := SmtSort.bv.inj (Sigma.mk.inj hexEq).1; subst hwe
      have hexVal : ex = Ops.Bv.bvextract u lo mr := dynVal_bv_inj hexEq; subst hexVal
      have hlo0 : lo = 0 :=
        Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hloP)).2); subst lo
      rcases den_num huP with ⟨zu, hzuEq, ht2⟩
      have hzu : Int.ofNat u = zu := eq_of_heq (Sigma.mk.inj hzuEq).2; subst zu
      rcases hgn2 with ⟨dv2, nu, ht2', hn2, _, hsem2⟩
      have hdv2 := den_var_eq ht2' ht2
      rcases hsem2 with hInt2 | ⟨_, _, _, hBv2⟩
      · rw [hdv2] at hInt2
        have hnu : u = nu := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hInt2).2); subst nu
        rcases huEqW with ⟨vL1, vR1, heAdd, heW1, hrelEq⟩
        have hPresAdd : ExprPreserves (eAdd (eReg 1) (eLit 1)) :=
          exprPreserves_bin (exprPreserves_pushr 1) (exprPreserves_pushi _) (.inl rfl)
        rcases evalExpr_add_mp (exprPreserves_pushr 2) hPresAdd heAdd with
          ⟨ua, ub, hua, hub, _, rfl⟩
        rcases evalExpr_add_mp (exprPreserves_pushr 1) (exprPreserves_pushi _) hub with
          ⟨pa, pb, hpa, hpb, _, rfl⟩
        have huaEq : ua = u := den_num_eq (evalExpr_eReg_mp hua).2.1 hn2; subst ua
        have hpaEq : pa = wp := den_num_eq (evalExpr_eReg_mp hpa).2.1 hn1; subst pa
        have hpbEq : pb = 1 := evalExpr_eLit_mp (by decide) hpb; subst pb
        have hvR1 : vR1 = w := den_num_eq (evalExpr_eReg_mp heW1).2.1 hn0; subst vR1
        have huSum : u + wp + 1 = w := by have := beq_iff_eq.mp hrelEq; omega
        rcases hpow2 with ⟨dv1, w1', z1', ht1', hlit1, hpred1⟩
        have hdv1 := den_var_eq ht1' ht1
        rcases hlit1 with ⟨_, h0⟩ | ⟨_, _, _, hbv1⟩
        · rw [hdv1] at h0; cases (Sigma.mk.inj h0).1
        · rw [hdv1] at hbv1
          have hw1' : w = w1' := SmtSort.bv.inj (Sigma.mk.inj hbv1).1; subst hw1'
          simp only [evalLitPred] at hpred1
          cases hek : evalExpr si.nums (eReg 1) with
          | none => rw [hek] at hpred1; cases hpred1
          | some k =>
            rw [hek] at hpred1
            have hk : k = wp := den_num_eq (evalExpr_eReg_mp hek).2.1 hn1; subst k
            simp only [Bool.and_eq_true, beq_iff_eq] at hpred1
            have hz1' : z1' = (2 : Int) ^ wp := hpred1.2; subst hz1'
            have hcPow : BitVec.ofNat w z1.toNat = BitVec.ofNat w (2 ^ wp) :=
              (dynVal_bv_inj hbv1).trans bitVec_ofNat_pow2_eq
            rcases den_appv_bv (op := .bvmul) rfl hmr with ⟨dvsR, xsR, hItR, hMapR, hposR, hmrEq⟩
            subst hmrEq
            rcases hItR with ⟨s0R, tr1, rfl, hs0R, hItR1⟩
            rcases hItR1 with ⟨s1R, tr2, rfl, hs1R, htr2⟩
            have htr2Nil : tr2 = [] := htr2; subst htr2Nil; rw [List.append_nil] at hMapR
            rcases list_append_eq_map_bv hMapR with ⟨b0, b1, rfl, hb0Map, hb1Map⟩
            have h0 : (a0.map (fun b => (⟨.bv w, b⟩ : DynVal tm.R tm.U tm.D))) =
                b0.map (fun b => ⟨.bv wr, b⟩) := by rw [← hs0Map, den_list_eq hs0 hs0R, hb0Map]
            have h1 : (a1.map (fun b => (⟨.bv w, b⟩ : DynVal tm.R tm.U tm.D))) =
                b1.map (fun b => ⟨.bv wr, b⟩) := by rw [← hs1Map, den_list_eq hs1 hs1R, hb1Map]
            have hmain : ∀ (hwEq : w = wr),
                (⟨.bv w, bvVariadicFold .bvmul (a0 ++ BitVec.ofNat w z1.toNat :: a1)⟩ :
                  DynVal tm.R tm.U tm.D) =
                ⟨.bv ((u - 0 + 1) + wp),
                  Ops.Bv.bvconcat (Ops.Bv.bvextract u 0 (bvVariadicFold .bvmul (b0 ++ b1)))
                    (BitVec.ofNat wp zpI.toNat)⟩ := by
              intro hwEq; subst hwEq
              have ha0 : a0 = b0 := map_bv_inj h0; subst ha0
              have ha1 : a1 = b1 := map_bv_inj h1; subst ha1
              rw [hcPow, hzp0, bvFold_append (op := .bvmul) rfl, bvFold_cons (op := .bvmul) rfl,
                bvFold_append (op := .bvmul) rfl]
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
            | cons x _ =>
              cases b0 with
              | nil => cases h0
              | cons y _ =>
                simp only [List.map_cons, List.cons.injEq] at h0
                exact hmain (SmtSort.bv.inj (Sigma.mk.inj h0.1).1)
            | nil =>
              cases a1 with
              | cons x _ =>
                cases b1 with
                | nil => cases h1
                | cons y _ =>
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
      · rw [hdv2] at hBv2; cases (Sigma.mk.inj hBv2).1

rare_rewrite bv_mult_pow2_2 :
  [pEq (pvar 1) (bvxNegPow2 (eReg 1) (eReg 0))] ⊢
  pBvMulV [plist 0, pvar 0, plist 1, pbvlit 1 0, plist 2] ↦
    pBvConcat
      (pBvExtract (pnum 2) (pnumx (eLit 0))
        (pBvNeg (pBvMulV [plist 0, pvar 0, plist 1, plist 2] true)))
      (pbvlit 3 1)
    with [gNumv 2 2, gLitZero 3, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
      gNumEq (eAdd (eReg 2) (eAdd (eReg 1) (eLit 1))) (eReg 0)]
  by
    intro tm si hg hp vL vR hL hR _
    have hgn2 : SemGuardHolds tm si (gNumv 2 2) := hg _ (List.mem_cons_self ..)
    have hgz3 : SemGuardHolds tm si (gLitZero 3) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hposP : SemGuardHolds tm si (gNumLt (eLit 0) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hpLtW : SemGuardHolds tm si (gNumLt (eReg 1) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have huEqW : SemGuardHolds tm si (gNumEq (eAdd (eReg 2) (eAdd (eReg 1) (eLit 1))) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpDen, hvpHolds⟩
    rcases den_appv_bv_any (op := .bvmul) rfl hL (.inl rfl) with
      ⟨w, dvsL, xsL, hItL, hMapL, _, rfl⟩
    rcases hItL with ⟨s0, t1, rfl, hs0, hIt1⟩
    rcases hIt1 with ⟨dx, t2, rfl, hdx, hIt2⟩
    rcases hIt2 with ⟨s1, t3, rfl, hs1, hIt3⟩
    rcases hIt3 with ⟨dlit, t4, rfl, hdlit, hIt4⟩
    rcases hIt4 with ⟨s2, t5, rfl, hs2, ht5⟩
    have ht5Nil : t5 = [] := ht5; subst ht5Nil; rw [List.append_nil] at hMapL
    rcases list_append_eq_map_bv hMapL with ⟨a0, r1, rfl, hs0Map, hr1⟩
    rcases list_cons_eq_map_bv hr1 with ⟨x0, r2, rfl, rfl, hr2⟩
    rcases list_append_eq_map_bv hr2 with ⟨a1, r3, rfl, hs1Map, hr3⟩
    rcases list_cons_eq_map_bv hr3 with ⟨cVal, a2, rfl, rfl, hs2Map⟩
    rcases den_bvlit hdlit with ⟨w1, z1, _, _, _, _, hcEq, ht1, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hcEq).1; subst hw1
    have hcDef : cVal = BitVec.ofNat w z1.toNat := dynVal_bv_inj hcEq; subst hcDef
    rcases den_bvconcat hR with ⟨we, wp, ex, zp, hex, hzp, rfl⟩
    rcases den_bvlit hzp with ⟨wp', zpI, _, _, _, _, hzpEq, ht3', hn1⟩
    have hwp : wp = wp' := SmtSort.bv.inj (Sigma.mk.inj hzpEq).1; subst hwp
    have hzpVal : zp = BitVec.ofNat wp zpI.toNat := dynVal_bv_inj hzpEq; subst hzpVal
    rcases hgz3 with ⟨dv3, w3, z3, ht3'', hlit3, hpred3⟩
    have hdv3 := den_var_eq ht3'' ht3'
    have hz3 : z3 = 0 := by simpa [evalLitPred] using hpred3
    subst hz3
    rcases hlit3 with ⟨_, h0⟩ | ⟨_, _, _, hbv3⟩
    · rw [hdv3] at h0; cases (Sigma.mk.inj h0).1
    · rw [hdv3] at hbv3
      have hw3 : wp = w3 := SmtSort.bv.inj (Sigma.mk.inj hbv3).1; subst hw3
      have hzp0 : BitVec.ofNat wp zpI.toNat = 0#wp := dynVal_bv_inj hbv3
      rcases hposP with ⟨v0, vpN, he0, hep, hrelP⟩
      have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst hv0
      have hvpN : vpN = wp := den_num_eq (evalExpr_eReg_mp hep).2.1 hn1; subst vpN
      have hpPos : 0 < wp := of_decide_eq_true hrelP
      rcases hpLtW with ⟨vp2, vw2, hep2, hew2, hrelPW⟩
      have hvp2 : vp2 = wp := den_num_eq (evalExpr_eReg_mp hep2).2.1 hn1; subst vp2
      have hvw2 : vw2 = w := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
      have hpLt : wp < w := of_decide_eq_true hrelPW
      rcases den_bvextract hex with ⟨u, lo, wr, negMr, huP, hloP, hnegMr, hexEq⟩
      have hwe : we = u - lo + 1 := SmtSort.bv.inj (Sigma.mk.inj hexEq).1; subst hwe
      have hexVal : ex = Ops.Bv.bvextract u lo negMr := dynVal_bv_inj hexEq; subst hexVal
      have hlo0 : lo = 0 :=
        Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hloP)).2); subst lo
      rcases den_num huP with ⟨zu, hzuEq, ht2⟩
      have hzu : Int.ofNat u = zu := eq_of_heq (Sigma.mk.inj hzuEq).2; subst zu
      rcases hgn2 with ⟨dv2, nu, ht2', hn2, _, hsem2⟩
      have hdv2 := den_var_eq ht2' ht2
      rcases hsem2 with hInt2 | ⟨_, _, _, hBv2⟩
      · rw [hdv2] at hInt2
        have hnu : u = nu := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hInt2).2); subst nu
        rcases huEqW with ⟨vL1, vR1, heAdd, heW1, hrelEq⟩
        have hPresAdd : ExprPreserves (eAdd (eReg 1) (eLit 1)) :=
          exprPreserves_bin (exprPreserves_pushr 1) (exprPreserves_pushi _) (.inl rfl)
        rcases evalExpr_add_mp (exprPreserves_pushr 2) hPresAdd heAdd with
          ⟨ua, ub, hua, hub, _, rfl⟩
        rcases evalExpr_add_mp (exprPreserves_pushr 1) (exprPreserves_pushi _) hub with
          ⟨pa, pb, hpa, hpb, _, rfl⟩
        have huaEq : ua = u := den_num_eq (evalExpr_eReg_mp hua).2.1 hn2; subst ua
        have hpaEq : pa = wp := den_num_eq (evalExpr_eReg_mp hpa).2.1 hn1; subst pa
        have hpbEq : pb = 1 := evalExpr_eLit_mp (by decide) hpb; subst pb
        have hvR1 : vR1 = w := den_num_eq (evalExpr_eReg_mp heW1).2.1 hn0; subst vR1
        have huSum : u + wp + 1 = w := by have := beq_iff_eq.mp hrelEq; omega
        -- Unpack premise `pEq (pvar 1) (bvxNegPow2 (eReg 1) (eReg 0))`
        rcases den_eq hvpDen with ⟨σp, pA, pB, hpA, hpB, rfl⟩
        have hpEqVal : pA = pB := hvpHolds
        have hσp : σp = .bv w := (Sigma.mk.inj (den_var_eq hpA ht1)).1; subst hσp
        have hpAVal : pA = BitVec.ofNat w z1.toNat := dynVal_bv_inj (den_var_eq hpA ht1)
        rcases den_bvx_negpow2 hpB with ⟨wpB, ppB, hewP, _, hepP, _, hpBEq⟩
        have hwpB : w = wpB := SmtSort.bv.inj (Sigma.mk.inj hpBEq).1; subst hwpB
        have hppB : ppB = wp := den_num_eq (evalExpr_eReg_mp hepP).2.1 hn1; subst ppB
        have hpBVal : pB = Ops.Bv.bvneg (BitVec.ofNat w (2 ^ wp)) := dynVal_bv_inj hpBEq
        have hcNegPow : BitVec.ofNat w z1.toNat = Ops.Bv.bvneg (BitVec.ofNat w (2 ^ wp)) :=
          hpAVal.symm.trans (hpEqVal.trans hpBVal)
        rcases den_bvneg hnegMr with ⟨wr', mr, hmr, hnegEq⟩
        have hwr' : wr = wr' := SmtSort.bv.inj (Sigma.mk.inj hnegEq).1; subst hwr'
        have hnegVal : negMr = Ops.Bv.bvneg mr := dynVal_bv_inj hnegEq; subst hnegVal
        rcases den_appv_bv (op := .bvmul) rfl hmr with ⟨dvsR, xsR, hItR, hMapR, _, hmrEq⟩
        subst hmrEq
        rcases hItR with ⟨s0R, tr1, rfl, hs0R, hItR1⟩
        rcases hItR1 with ⟨dxR, tr2, rfl, hdxR, hItR2⟩
        rcases hItR2 with ⟨s1R, tr3, rfl, hs1R, hItR3⟩
        rcases hItR3 with ⟨s2R, tr4, rfl, hs2R, htr4⟩
        have htr4Nil : tr4 = [] := htr4; subst htr4Nil; rw [List.append_nil] at hMapR
        rcases list_append_eq_map_bv hMapR with ⟨b0, br1, rfl, hb0Map, hbr1⟩
        rcases list_cons_eq_map_bv hbr1 with ⟨xR, br2, rfl, rfl, hbr2⟩
        rcases list_append_eq_map_bv hbr2 with ⟨b1, b2, rfl, hb1Map, hb2Map⟩
        rcases den_var_bv_eq hdx hdxR with ⟨rfl, rfl⟩
        rw [den_list_eq hs0 hs0R, hb0Map] at hs0Map
        rw [den_list_eq hs1 hs1R, hb1Map] at hs1Map
        rw [den_list_eq hs2 hs2R, hb2Map] at hs2Map
        have ha0 : a0 = b0 := (map_bv_inj hs0Map).symm; subst ha0
        have ha1 : a1 = b1 := (map_bv_inj hs1Map).symm; subst ha1
        have ha2 : a2 = b2 := (map_bv_inj hs2Map).symm; subst ha2
        rw [hcNegPow, hzp0, bvFold_append (op := .bvmul) rfl, bvFold_cons (op := .bvmul) rfl,
          bvFold_append (op := .bvmul) rfl, bvFold_cons (op := .bvmul) rfl,
          bvFold_append (op := .bvmul) rfl, bvFold_cons (op := .bvmul) rfl,
          bvFold_append (op := .bvmul) rfl]
        have hrearr :
            Ops.Bv.bvmul (bvVariadicFold .bvmul a0)
              (Ops.Bv.bvmul x0 (Ops.Bv.bvmul (bvVariadicFold .bvmul a1)
                (Ops.Bv.bvmul (Ops.Bv.bvneg (BitVec.ofNat w (2 ^ wp)))
                  (bvVariadicFold .bvmul a2)))) =
            Ops.Bv.bvmul
              (Ops.Bv.bvmul (bvVariadicFold .bvmul a0)
                (Ops.Bv.bvmul x0 (Ops.Bv.bvmul (bvVariadicFold .bvmul a1)
                  (bvVariadicFold .bvmul a2))))
              (Ops.Bv.bvneg (BitVec.ofNat w (2 ^ wp))) := by
          simp only [Ops.Bv.bvmul, BitVec.mul_assoc, BitVec.mul_comm]
        rw [hrearr]
        exact bvmul_negPow2_eq_concat_neg hpPos hpLt huSum _
      · rw [hdv2] at hBv2; cases (Sigma.mk.inj hBv2).1

rare_rewrite bv_mult_pow2_2b :
  [pEq (pvar 1) (bvxNegPow2 (eReg 1) (eReg 0))] ⊢
  pBvMulV [plist 0, pvar 0, plist 1, pbvlit 1 0, plist 2] ↦
    pBvNeg (pBvConcat
      (pBvExtract (pnum 2) (pnumx (eLit 0))
        (pBvMulV [plist 0, pvar 0, plist 1, plist 2] true))
      (pbvlit 3 1))
    with [gNumv 2 2, gLitZero 3, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
      gNumEq (eAdd (eReg 2) (eAdd (eReg 1) (eLit 1))) (eReg 0)]
  by
    intro tm si hg hp vL vR hL hR _
    have hgn2 : SemGuardHolds tm si (gNumv 2 2) := hg _ (List.mem_cons_self ..)
    have hgz3 : SemGuardHolds tm si (gLitZero 3) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hposP : SemGuardHolds tm si (gNumLt (eLit 0) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hpLtW : SemGuardHolds tm si (gNumLt (eReg 1) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have huEqW : SemGuardHolds tm si (gNumEq (eAdd (eReg 2) (eAdd (eReg 1) (eLit 1))) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpDen, hvpHolds⟩
    rcases den_appv_bv_any (op := .bvmul) rfl hL (.inl rfl) with
      ⟨w, dvsL, xsL, hItL, hMapL, _, rfl⟩
    rcases hItL with ⟨s0, t1, rfl, hs0, hIt1⟩
    rcases hIt1 with ⟨dx, t2, rfl, hdx, hIt2⟩
    rcases hIt2 with ⟨s1, t3, rfl, hs1, hIt3⟩
    rcases hIt3 with ⟨dlit, t4, rfl, hdlit, hIt4⟩
    rcases hIt4 with ⟨s2, t5, rfl, hs2, ht5⟩
    have ht5Nil : t5 = [] := ht5; subst ht5Nil; rw [List.append_nil] at hMapL
    rcases list_append_eq_map_bv hMapL with ⟨a0, r1, rfl, hs0Map, hr1⟩
    rcases list_cons_eq_map_bv hr1 with ⟨x0, r2, rfl, rfl, hr2⟩
    rcases list_append_eq_map_bv hr2 with ⟨a1, r3, rfl, hs1Map, hr3⟩
    rcases list_cons_eq_map_bv hr3 with ⟨cVal, a2, rfl, rfl, hs2Map⟩
    rcases den_bvlit hdlit with ⟨w1, z1, _, _, _, _, hcEq, ht1, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hcEq).1; subst hw1
    have hcDef : cVal = BitVec.ofNat w z1.toNat := dynVal_bv_inj hcEq; subst hcDef
    rcases den_bvneg hR with ⟨wNeg, cR, hcR, rfl⟩
    rcases den_bvconcat hcR with ⟨we, wp, ex, zp, hex, hzp, hcREq⟩
    have hwNeg : wNeg = we + wp := SmtSort.bv.inj (Sigma.mk.inj hcREq).1; subst hwNeg
    have hcRVal : cR = Ops.Bv.bvconcat ex zp := dynVal_bv_inj hcREq; subst hcRVal
    rcases den_bvlit hzp with ⟨wp', zpI, _, _, _, _, hzpEq, ht3', hn1⟩
    have hwp : wp = wp' := SmtSort.bv.inj (Sigma.mk.inj hzpEq).1; subst hwp
    have hzpVal : zp = BitVec.ofNat wp zpI.toNat := dynVal_bv_inj hzpEq; subst hzpVal
    rcases hgz3 with ⟨dv3, w3, z3, ht3'', hlit3, hpred3⟩
    have hdv3 := den_var_eq ht3'' ht3'
    have hz3 : z3 = 0 := by simpa [evalLitPred] using hpred3
    subst hz3
    rcases hlit3 with ⟨_, h0⟩ | ⟨_, _, _, hbv3⟩
    · rw [hdv3] at h0; cases (Sigma.mk.inj h0).1
    · rw [hdv3] at hbv3
      have hw3 : wp = w3 := SmtSort.bv.inj (Sigma.mk.inj hbv3).1; subst hw3
      have hzp0 : BitVec.ofNat wp zpI.toNat = 0#wp := dynVal_bv_inj hbv3
      rcases hposP with ⟨v0, vpN, he0, hep, hrelP⟩
      have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst hv0
      have hvpN : vpN = wp := den_num_eq (evalExpr_eReg_mp hep).2.1 hn1; subst vpN
      have hpPos : 0 < wp := of_decide_eq_true hrelP
      rcases hpLtW with ⟨vp2, vw2, hep2, hew2, hrelPW⟩
      have hvp2 : vp2 = wp := den_num_eq (evalExpr_eReg_mp hep2).2.1 hn1; subst vp2
      have hvw2 : vw2 = w := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
      have hpLt : wp < w := of_decide_eq_true hrelPW
      rcases den_bvextract hex with ⟨u, lo, wr, mr, huP, hloP, hmr, hexEq⟩
      have hwe : we = u - lo + 1 := SmtSort.bv.inj (Sigma.mk.inj hexEq).1; subst hwe
      have hexVal : ex = Ops.Bv.bvextract u lo mr := dynVal_bv_inj hexEq; subst hexVal
      have hlo0 : lo = 0 :=
        Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hloP)).2); subst lo
      rcases den_num huP with ⟨zu, hzuEq, ht2⟩
      have hzu : Int.ofNat u = zu := eq_of_heq (Sigma.mk.inj hzuEq).2; subst zu
      rcases hgn2 with ⟨dv2, nu, ht2', hn2, _, hsem2⟩
      have hdv2 := den_var_eq ht2' ht2
      rcases hsem2 with hInt2 | ⟨_, _, _, hBv2⟩
      · rw [hdv2] at hInt2
        have hnu : u = nu := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hInt2).2); subst nu
        rcases huEqW with ⟨vL1, vR1, heAdd, heW1, hrelEq⟩
        have hPresAdd : ExprPreserves (eAdd (eReg 1) (eLit 1)) :=
          exprPreserves_bin (exprPreserves_pushr 1) (exprPreserves_pushi _) (.inl rfl)
        rcases evalExpr_add_mp (exprPreserves_pushr 2) hPresAdd heAdd with
          ⟨ua, ub, hua, hub, _, rfl⟩
        rcases evalExpr_add_mp (exprPreserves_pushr 1) (exprPreserves_pushi _) hub with
          ⟨pa, pb, hpa, hpb, _, rfl⟩
        have huaEq : ua = u := den_num_eq (evalExpr_eReg_mp hua).2.1 hn2; subst ua
        have hpaEq : pa = wp := den_num_eq (evalExpr_eReg_mp hpa).2.1 hn1; subst pa
        have hpbEq : pb = 1 := evalExpr_eLit_mp (by decide) hpb; subst pb
        have hvR1 : vR1 = w := den_num_eq (evalExpr_eReg_mp heW1).2.1 hn0; subst vR1
        have huSum : u + wp + 1 = w := by have := beq_iff_eq.mp hrelEq; omega
        rcases den_eq hvpDen with ⟨σp, pA, pB, hpA, hpB, rfl⟩
        have hpEqVal : pA = pB := hvpHolds
        have hσp : σp = .bv w := (Sigma.mk.inj (den_var_eq hpA ht1)).1; subst hσp
        have hpAVal : pA = BitVec.ofNat w z1.toNat := dynVal_bv_inj (den_var_eq hpA ht1)
        rcases den_bvx_negpow2 hpB with ⟨wpB, ppB, _, _, hepP, _, hpBEq⟩
        have hwpB : w = wpB := SmtSort.bv.inj (Sigma.mk.inj hpBEq).1; subst hwpB
        have hppB : ppB = wp := den_num_eq (evalExpr_eReg_mp hepP).2.1 hn1; subst ppB
        have hpBVal : pB = Ops.Bv.bvneg (BitVec.ofNat w (2 ^ wp)) := dynVal_bv_inj hpBEq
        have hcNegPow : BitVec.ofNat w z1.toNat = Ops.Bv.bvneg (BitVec.ofNat w (2 ^ wp)) :=
          hpAVal.symm.trans (hpEqVal.trans hpBVal)
        rcases den_appv_bv (op := .bvmul) rfl hmr with ⟨dvsR, xsR, hItR, hMapR, _, hmrEq⟩
        subst hmrEq
        rcases hItR with ⟨s0R, tr1, rfl, hs0R, hItR1⟩
        rcases hItR1 with ⟨dxR, tr2, rfl, hdxR, hItR2⟩
        rcases hItR2 with ⟨s1R, tr3, rfl, hs1R, hItR3⟩
        rcases hItR3 with ⟨s2R, tr4, rfl, hs2R, htr4⟩
        have htr4Nil : tr4 = [] := htr4; subst htr4Nil; rw [List.append_nil] at hMapR
        rcases list_append_eq_map_bv hMapR with ⟨b0, br1, rfl, hb0Map, hbr1⟩
        rcases list_cons_eq_map_bv hbr1 with ⟨xR, br2, rfl, rfl, hbr2⟩
        rcases list_append_eq_map_bv hbr2 with ⟨b1, b2, rfl, hb1Map, hb2Map⟩
        rcases den_var_bv_eq hdx hdxR with ⟨rfl, rfl⟩
        rw [den_list_eq hs0 hs0R, hb0Map] at hs0Map
        rw [den_list_eq hs1 hs1R, hb1Map] at hs1Map
        rw [den_list_eq hs2 hs2R, hb2Map] at hs2Map
        have ha0 : a0 = b0 := (map_bv_inj hs0Map).symm; subst ha0
        have ha1 : a1 = b1 := (map_bv_inj hs1Map).symm; subst ha1
        have ha2 : a2 = b2 := (map_bv_inj hs2Map).symm; subst ha2
        rw [hcNegPow, hzp0, bvFold_append (op := .bvmul) rfl, bvFold_cons (op := .bvmul) rfl,
          bvFold_append (op := .bvmul) rfl, bvFold_cons (op := .bvmul) rfl,
          bvFold_append (op := .bvmul) rfl, bvFold_cons (op := .bvmul) rfl,
          bvFold_append (op := .bvmul) rfl]
        have hrearr :
            Ops.Bv.bvmul (bvVariadicFold .bvmul a0)
              (Ops.Bv.bvmul x0 (Ops.Bv.bvmul (bvVariadicFold .bvmul a1)
                (Ops.Bv.bvmul (Ops.Bv.bvneg (BitVec.ofNat w (2 ^ wp)))
                  (bvVariadicFold .bvmul a2)))) =
            Ops.Bv.bvmul
              (Ops.Bv.bvmul (bvVariadicFold .bvmul a0)
                (Ops.Bv.bvmul x0 (Ops.Bv.bvmul (bvVariadicFold .bvmul a1)
                  (bvVariadicFold .bvmul a2))))
              (Ops.Bv.bvneg (BitVec.ofNat w (2 ^ wp))) := by
          simp only [Ops.Bv.bvmul, BitVec.mul_assoc, BitVec.mul_comm]
        rw [hrearr]
        exact bvmul_negPow2_eq_neg_concat hpPos hpLt huSum _
      · rw [hdv2] at hBv2; cases (Sigma.mk.inj hBv2).1

/-! ## 3. Overflow & Signed Division/Remainder/Modulo Eliminations (9 Rules) -/

rare_rewrite bv_nego_eliminate :
  pBvNego (pvar 0) ↦ withBvWidth 0 0 (pEq (pvar 0) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 0)))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvnego hL with ⟨w, x, hx, rfl⟩
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR'⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_eq hR' with ⟨σ, a, b, ha, hb, rfl⟩
    have hσ : σ = .bv w := (Sigma.mk.inj (den_var_eq ha hx)).1; subst hσ
    have haVal : a = x := dynVal_bv_inj (den_var_eq ha hx); subst haVal
    rcases den_bvx_pow2 hb with ⟨w2, p, hew, _, hep, _, hbEq⟩
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbEq).1; subst hw2
    have hbVal : b = BitVec.ofNat w (2 ^ p) := dynVal_bv_inj hbEq; subst hbVal
    rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) hep with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = w := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn0; subst sa
    have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb
    exact dynVal_eq_of_bool_iff (bvnego_iff_eq_pow2 hwPos a)

rare_rewrite bv_uaddo_eliminate :
  papp .bvuaddo [pvar 0, pvar 1] ↦
    withBvWidth 0 0 (pEq
      (pBvExtract (pnumx (eReg 0)) (pnumx (eReg 0))
        (pBvAdd2 (pBvConcat (bvxVal (eLit 0) (eLit 1)) (pvar 0))
          (pBvConcat (bvxVal (eLit 0) (eLit 1)) (pvar 1))))
      (bvxVal (eLit 1) (eLit 1)))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvuaddo) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, _, _⟩, hR'⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_eq hR' with ⟨σ, a, b, ha, hb, rfl⟩
    have hb1 := den_bvx_val11 hb
    have hσ : σ = .bv 1 := (Sigma.mk.inj hb1).1; subst hσ
    have hbVal : b = 1#1 := dynVal_bv_inj hb1; subst hbVal
    rcases den_bvextract ha with ⟨hi, lo, ws, s, hhi, hlo, hs, haEq⟩
    rcases den_numx hhi with ⟨hiN, heHi, hhiEq⟩
    have hhiN : hi = hiN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiEq).2); subst hi
    have hhiW : hiN = w := den_num_eq (evalExpr_eReg_mp heHi).2.1 hn0; subst hiN
    rcases den_numx hlo with ⟨loN, heLo, hloEq⟩
    have hloN : lo = loN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hloEq).2); subst lo
    have hloW : loN = w := den_num_eq (evalExpr_eReg_mp heLo).2.1 hn0; subst loN
    rcases den_bv_nary2 (op := .bvadd) rfl hs with ⟨ws', c1, c2, hc1, hc2, hsEq⟩
    have hws' : ws = ws' := SmtSort.bv.inj (Sigma.mk.inj hsEq).1; subst hws'
    have hsVal : s = Ops.Bv.bvadd c1 c2 := dynVal_bv_inj hsEq; subst hsVal
    rcases den_bvconcat hc1 with ⟨w0a, wxa, z0a, xa, hz0a, hxa, hc1Eq⟩
    have hz0a' := den_bvx_val01 hz0a
    have hw0a : w0a = 1 := SmtSort.bv.inj (Sigma.mk.inj hz0a').1; subst hw0a
    have hz0aVal : z0a = 0#1 := dynVal_bv_inj hz0a'; subst hz0aVal
    rcases den_var_bv_eq hx hxa with ⟨rfl, rfl⟩
    have hws : ws = 1 + w := SmtSort.bv.inj (Sigma.mk.inj hc1Eq).1; subst hws
    have hc1Val : c1 = Ops.Bv.bvconcat (0#1) x := dynVal_bv_inj hc1Eq; subst hc1Val
    rcases den_bvconcat hc2 with ⟨w0b, wyb, z0b, yb, hz0b, hyb, hc2Eq⟩
    have hz0b' := den_bvx_val01 hz0b
    have hw0b : w0b = 1 := SmtSort.bv.inj (Sigma.mk.inj hz0b').1; subst hw0b
    have hz0bVal : z0b = 0#1 := dynVal_bv_inj hz0b'; subst hz0bVal
    rcases den_var_bv_eq hy hyb with ⟨rfl, rfl⟩
    have hc2Val : c2 = Ops.Bv.bvconcat (0#1) y := dynVal_bv_inj hc2Eq; subst hc2Val
    apply dynVal_eq_of_bool_iff
    have hEqIff : (a = 1#1) ↔ (⟨.bv (w - w + 1), Ops.Bv.bvextract w w
        (Ops.Bv.bvadd (Ops.Bv.bvconcat (0#1) x) (Ops.Bv.bvconcat (0#1) y))⟩ :
        DynVal tm.R tm.U tm.D) = ⟨.bv 1, 1#1⟩ := by
      rw [← haEq]
      exact ⟨congrArg (Sigma.mk (SmtSort.bv 1)), dynVal_bv_inj⟩
    rw [hEqIff]
    exact bvuaddo_iff_extract x y

rare_rewrite bv_saddo_eliminate :
  papp .bvsaddo [pvar 0, pvar 1] ↦
    withBvWidth 0 0 (pAnd2
      (pEq (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 1)))
      (pNot (pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1)))
          (pBvAdd2 (pvar 0) (pvar 1))))))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvsaddo) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR'⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    have hSub1 : ∀ {e : Nat}, evalExpr si.nums (eSub (eReg 0) (eLit 1)) = some e → e = w - 1 := by
      intro e he
      rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) he with
        ⟨sa, sb, hsa, hsb, _, rfl⟩
      have hsaEq : sa = w := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn0; subst sa
      have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb
      rfl
    have hMsbEx : ∀ {p : Pat} {z : BitVec w} {v : DynVal tm.R tm.U tm.D},
        PatDenotes tm si p ⟨.bv w, z⟩ →
        (∀ v', PatDenotes tm si p v' → v' = ⟨.bv w, z⟩) →
        PatDenotes tm si
          (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) p) v →
        v = ⟨.bv ((w - 1) - (w - 1) + 1), Ops.Bv.bvextract (w - 1) (w - 1) z⟩ := by
      intro p z v _ hdet hex
      rcases den_bvextract hex with ⟨hi, lo, wz, zv, hhi, hlo, hzp, rfl⟩
      rcases den_numx hhi with ⟨hiN, heHi, hhiEq⟩
      have hhiN : hi = hiN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiEq).2); subst hi
      have hhiW := hSub1 heHi; subst hiN
      rcases den_numx hlo with ⟨loN, heLo, hloEq⟩
      have hloN : lo = loN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hloEq).2); subst lo
      have hloW := hSub1 heLo; subst loN
      have hzvEq := hdet _ hzp
      have hwz : wz = w := SmtSort.bv.inj (Sigma.mk.inj hzvEq).1; subst hwz
      have hzv : zv = z := dynVal_bv_inj hzvEq; subst hzv
      rfl
    rcases den_and2 hR' with ⟨P, Q, hP, hQ, rfl⟩
    rcases den_eq hP with ⟨σ1, a1, b1, ha1, hb1, hPEq⟩
    have hP' : P = (a1 = b1) := eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
    have ha1' := hMsbEx hx (fun _ hv => den_var_eq hv hx) ha1
    have hb1' := hMsbEx hy (fun _ hv => den_var_eq hv hy) hb1
    have hσ1 : σ1 = .bv ((w - 1) - (w - 1) + 1) := (Sigma.mk.inj ha1').1; subst hσ1
    have ha1V : a1 = Ops.Bv.bvextract (w - 1) (w - 1) x := dynVal_bv_inj ha1'; subst ha1V
    have hb1V : b1 = Ops.Bv.bvextract (w - 1) (w - 1) y := dynVal_bv_inj hb1'; subst hb1V
    rcases den_not hQ with ⟨Q0, hQ0, hQEq⟩
    have hQ' : Q = ¬ Q0 := eq_of_heq (Sigma.mk.inj hQEq).2; subst hQ'
    rcases den_eq hQ0 with ⟨σ2, a2, b2, ha2, hb2, hQ0Eq⟩
    have hQ0' : Q0 = (a2 = b2) := eq_of_heq (Sigma.mk.inj hQ0Eq).2; subst hQ0'
    have ha2' := hMsbEx hx (fun _ hv => den_var_eq hv hx) ha2
    have haddDet : ∀ v', PatDenotes tm si (pBvAdd2 (pvar 0) (pvar 1)) v' →
        v' = ⟨.bv w, Ops.Bv.bvadd x y⟩ := by
      intro v' hv'
      rcases den_bv_nary2 (op := .bvadd) rfl hv' with ⟨wa, xa, ya, hxa, hya, rfl⟩
      rcases den_var_bv_eq hx hxa with ⟨rfl, rfl⟩
      have hyaEq : ya = y := den_var_bv_same hya hy; subst ya; rfl
    have haddDen : PatDenotes tm si (pBvAdd2 (pvar 0) (pvar 1)) ⟨.bv w, Ops.Bv.bvadd x y⟩ := by
      refine ⟨.bvadd, [⟨.bv w, x⟩, ⟨.bv w, y⟩], NodeOp.ofUInt16?_toUInt16 _, rfl,
        ⟨_, _, rfl, hx, _, _, rfl, hy, rfl⟩, ?_⟩
      exact (evalPatPureOp?_bv_nary_iff rfl).mpr ⟨w, x, [y], rfl, by
        simp [bvVariadicFold, foldLeft1]⟩
    have hb2' := hMsbEx haddDen haddDet hb2
    have hσ2 : σ2 = .bv ((w - 1) - (w - 1) + 1) := (Sigma.mk.inj ha2').1; subst hσ2
    have ha2V : a2 = Ops.Bv.bvextract (w - 1) (w - 1) x := dynVal_bv_inj ha2'; subst ha2V
    have hb2V : b2 = Ops.Bv.bvextract (w - 1) (w - 1) (Ops.Bv.bvadd x y) := dynVal_bv_inj hb2'
    subst hb2V
    apply dynVal_eq_of_bool_iff
    rw [bvCmpSem, bvsaddo_iff_msb hwPos x y, bvextract_msb_eq_iff hwPos,
      bvextract_msb_eq_iff hwPos]

rare_rewrite bv_usubo_eliminate :
  papp .bvusubo [pvar 0, pvar 1] ↦ pBvUlt (pvar 0) (pvar 1)
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvusubo) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_bv_cmp (op := .bvult) rfl hR with ⟨w2, x2, y2, hx2, hy2, rfl⟩
    rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
    have hyEq := den_var_bv_same hy hy2; subst hyEq
    exact dynVal_eq_of_bool_iff (bvusubo_iff_bvult x y)

rare_rewrite bv_ssubo_eliminate :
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
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvssubo) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR'⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    have hSub1 : ∀ {e : Nat}, evalExpr si.nums (eSub (eReg 0) (eLit 1)) = some e → e = w - 1 := by
      intro e he
      rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) he with
        ⟨sa, sb, hsa, hsb, _, rfl⟩
      have hsaEq : sa = w := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn0; subst sa
      have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb
      rfl
    have hMsbEx : ∀ {p : Pat} {z : BitVec w} {v : DynVal tm.R tm.U tm.D},
        (∀ v', PatDenotes tm si p v' → v' = ⟨.bv w, z⟩) →
        PatDenotes tm si
          (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) p) v →
        v = ⟨.bv ((w - 1) - (w - 1) + 1), Ops.Bv.bvextract (w - 1) (w - 1) z⟩ := by
      intro p z v hdet hex
      rcases den_bvextract hex with ⟨hi, lo, wz, zv, hhi, hlo, hzp, rfl⟩
      rcases den_numx hhi with ⟨hiN, heHi, hhiEq⟩
      have hhiN : hi = hiN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiEq).2); subst hi
      have hhiW := hSub1 heHi; subst hiN
      rcases den_numx hlo with ⟨loN, heLo, hloEq⟩
      have hloN : lo = loN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hloEq).2); subst lo
      have hloW := hSub1 heLo; subst loN
      have hzvEq := hdet _ hzp
      have hwz : wz = w := SmtSort.bv.inj (Sigma.mk.inj hzvEq).1; subst hwz
      have hzv : zv = z := dynVal_bv_inj hzvEq; subst hzv
      rfl
    rcases den_and2 hR' with ⟨P, Q, hP, hQ, rfl⟩
    rcases den_not hP with ⟨P0, hP0, hPEq⟩
    have hP' : P = ¬ P0 := eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
    rcases den_eq hP0 with ⟨σ1, a1, b1, ha1, hb1, hP0Eq⟩
    have hP0' : P0 = (a1 = b1) := eq_of_heq (Sigma.mk.inj hP0Eq).2; subst hP0'
    have ha1' := hMsbEx (p := pvar 0) (fun _ hv => den_var_eq hv hx) ha1
    have hb1' := hMsbEx (p := pvar 1) (fun _ hv => den_var_eq hv hy) hb1
    have hσ1 : σ1 = .bv ((w - 1) - (w - 1) + 1) := (Sigma.mk.inj ha1').1; subst hσ1
    have ha1V : a1 = Ops.Bv.bvextract (w - 1) (w - 1) x := dynVal_bv_inj ha1'; subst ha1V
    have hb1V : b1 = Ops.Bv.bvextract (w - 1) (w - 1) y := dynVal_bv_inj hb1'; subst hb1V
    rcases den_not hQ with ⟨Q0, hQ0, hQEq⟩
    have hQ' : Q = ¬ Q0 := eq_of_heq (Sigma.mk.inj hQEq).2; subst hQ'
    rcases den_eq hQ0 with ⟨σ2, a2, b2, ha2, hb2, hQ0Eq⟩
    have hQ0' : Q0 = (a2 = b2) := eq_of_heq (Sigma.mk.inj hQ0Eq).2; subst hQ0'
    have ha2' := hMsbEx (p := pvar 0) (fun _ hv => den_var_eq hv hx) ha2
    have hsubDet : ∀ v', PatDenotes tm si (pBvSub (pvar 0) (pvar 1)) v' →
        v' = ⟨.bv w, Ops.Bv.bvsub x y⟩ := by
      intro v' hv'
      rcases den_bv_bin (op := .bvsub) rfl hv' with ⟨wa, xa, ya, hxa, hya, rfl⟩
      rcases den_var_bv_eq hx hxa with ⟨rfl, rfl⟩
      have hyaEq : ya = y := den_var_bv_same hya hy; subst ya; rfl
    have hb2' := hMsbEx hsubDet hb2
    have hσ2 : σ2 = .bv ((w - 1) - (w - 1) + 1) := (Sigma.mk.inj ha2').1; subst hσ2
    have ha2V : a2 = Ops.Bv.bvextract (w - 1) (w - 1) x := dynVal_bv_inj ha2'; subst ha2V
    have hb2V : b2 = Ops.Bv.bvextract (w - 1) (w - 1) (Ops.Bv.bvsub x y) := dynVal_bv_inj hb2'
    subst hb2V
    apply dynVal_eq_of_bool_iff
    rw [bvCmpSem, bvssubo_iff_msb hwPos x y, bvextract_msb_eq_iff hwPos,
      bvextract_msb_eq_iff hwPos]

rare_rewrite bv_sdivo_eliminate :
  papp .bvsdivo [pvar 0, pvar 1] ↦
    withBvWidth 0 0 (pAnd2
      (pEq (pvar 0) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 0)))
      (pEq (pvar 1) (bvxOnes (eReg 0))))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvsdivo) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR'⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_and2 hR' with ⟨P, Q, hP, hQ, rfl⟩
    rcases den_eq hP with ⟨σ1, a1, b1, ha1, hb1, hPEq⟩
    have hP' : P = (a1 = b1) := eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
    have hσ1 : σ1 = .bv w := (Sigma.mk.inj (den_var_eq ha1 hx)).1; subst hσ1
    have ha1V : a1 = x := dynVal_bv_inj (den_var_eq ha1 hx); subst ha1V
    rcases den_bvx_pow2 hb1 with ⟨w1, p, _, _, hep, _, hb1Eq⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hb1Eq).1; subst hw1
    have hb1V : b1 = BitVec.ofNat w (2 ^ p) := dynVal_bv_inj hb1Eq; subst hb1V
    rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) hep with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = w := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn0; subst sa
    have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb
    rcases den_eq hQ with ⟨σ2, a2, b2, ha2, hb2, hQEq⟩
    have hQ' : Q = (a2 = b2) := eq_of_heq (Sigma.mk.inj hQEq).2; subst hQ'
    have hσ2 : σ2 = .bv w := (Sigma.mk.inj (den_var_eq ha2 hy)).1; subst hσ2
    have ha2V : a2 = y := dynVal_bv_inj (den_var_eq ha2 hy); subst ha2V
    rcases den_bvx_ones hb2 with ⟨w2, _, _, hb2Eq⟩
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hb2Eq).1; subst hw2
    have hb2V : b2 = BitVec.allOnes w := dynVal_bv_inj hb2Eq; subst hb2V
    exact dynVal_eq_of_bool_iff (bvsdivo_iff_eq hwPos a1 a2)

private theorem den_msb_is_one {tm : TheoryModel} {si : SemInst tm} {r w : Nat} {x : BitVec w}
    (hwPos : 0 < w) (hx : si.terms r = some ⟨.bv w, x⟩) (hn0 : si.nums 0 = some w)
    {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si
      (pEq (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar r))
        (bvxVal (eLit 1) (eLit 1))) v) :
    v = ⟨.bool, x.msb = true⟩ := by
  rcases den_eq h with ⟨σ, a, b, ha, hb, rfl⟩
  have hb1 := den_bvx_val11 hb
  have hσ : σ = .bv 1 := (Sigma.mk.inj hb1).1; subst hσ
  have hbVal : b = 1#1 := dynVal_bv_inj hb1; subst hbVal
  rcases den_bvextract ha with ⟨hi, lo, wx, xv, hhi, hlo, hxv, haEq⟩
  rcases den_var_bv_eq hx hxv with ⟨rfl, rfl⟩
  simp only [BitVec.cast_eq] at haEq
  rcases den_numx hhi with ⟨hiN, heHi, hhiEq⟩
  have hhiN : hi = hiN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiEq).2); subst hi
  rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) heHi with
    ⟨sa1, sb1, hsa1, hsb1, _, rfl⟩
  have hsa1Eq : sa1 = w := den_num_eq (evalExpr_eReg_mp hsa1).2.1 hn0; subst sa1
  have hsb1Eq : sb1 = 1 := evalExpr_eLit_mp (by decide) hsb1; subst sb1
  rcases den_numx hlo with ⟨loN, heLo, hloEq⟩
  have hloN : lo = loN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hloEq).2); subst lo
  rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) heLo with
    ⟨sa2, sb2, hsa2, hsb2, _, rfl⟩
  have hsa2Eq : sa2 = w := den_num_eq (evalExpr_eReg_mp hsa2).2.1 hn0; subst sa2
  have hsb2Eq : sb2 = 1 := evalExpr_eLit_mp (by decide) hsb2; subst sb2
  apply dynVal_eq_of_bool_iff
  have hIff : (a = 1#1) ↔
      (⟨.bv ((w - 1) - (w - 1) + 1), Ops.Bv.bvextract (w - 1) (w - 1) x⟩ :
        DynVal tm.R tm.U tm.D) = ⟨.bv 1, 1#1⟩ := by
    rw [← haEq]; exact ⟨congrArg (Sigma.mk (SmtSort.bv 1)), dynVal_bv_inj⟩
  rw [hIff]
  exact bvextract_msb_eq_one_iff hwPos x

private theorem den_msb_is_zero {tm : TheoryModel} {si : SemInst tm} {r w : Nat} {x : BitVec w}
    (hwPos : 0 < w) (hx : si.terms r = some ⟨.bv w, x⟩) (hn0 : si.nums 0 = some w)
    {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si
      (pNot (pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar r))
        (bvxVal (eLit 1) (eLit 1)))) v) :
    v = ⟨.bool, x.msb = false⟩ := by
  rcases den_not h with ⟨P, hP, rfl⟩
  have hP1 := den_msb_is_one hwPos hx hn0 hP
  have hP' : P = (x.msb = true) := eq_of_heq (Sigma.mk.inj hP1).2; subst hP'
  exact dynVal_eq_of_bool_iff (by cases x.msb <;> simp)

rare_rewrite bv_sdiv_eliminate :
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
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_bin (op := .bvsdiv) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR1⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_ite hR1 with ⟨c1, σ1, t1, e1, hc1, ht1, he1, rfl⟩
    rcases den_and2 hc1 with ⟨p1a, p1b, hp1a, hp1b, hc1Eq⟩
    have hp1a' : p1a = (x.msb = false) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_zero hwPos hx hn0 hp1a)).2; subst hp1a'
    have hp1b' : p1b = (y.msb = false) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_zero hwPos hy hn0 hp1b)).2; subst hp1b'
    have hc1' : c1 = (x.msb = false ∧ y.msb = false) :=
      eq_of_heq (Sigma.mk.inj hc1Eq).2; subst hc1'
    rcases den_bv_bin (op := .bvudiv) rfl ht1 with ⟨wt1, xt1, yt1, hxt1, hyt1, ht1Eq⟩
    rcases den_var_bv_eq hx hxt1 with ⟨rfl, rfl⟩
    have hyt1Eq : yt1 = y := den_var_bv_same hyt1 hy; subst yt1
    have hσ1 : σ1 = .bv w := (Sigma.mk.inj ht1Eq).1; subst hσ1
    have ht1V : t1 = Ops.Bv.bvudiv x y := dynVal_bv_inj ht1Eq; subst ht1V
    rcases den_ite he1 with ⟨c2, σ2, t2, e2, hc2, ht2, he2, he1Eq⟩
    have hσ2 : σ2 = .bv w := (Sigma.mk.inj he1Eq).1.symm; subst hσ2
    have he1V : e1 = Ops.Core.smtIte c2 t2 e2 := dynVal_bv_inj he1Eq; subst he1V
    rcases den_and2 hc2 with ⟨p2a, p2b, hp2a, hp2b, hc2Eq⟩
    have hp2a' : p2a = (x.msb = true) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_one hwPos hx hn0 hp2a)).2; subst hp2a'
    have hp2b' : p2b = (y.msb = false) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_zero hwPos hy hn0 hp2b)).2; subst hp2b'
    have hc2' : c2 = (x.msb = true ∧ y.msb = false) :=
      eq_of_heq (Sigma.mk.inj hc2Eq).2; subst hc2'
    rcases den_bvneg ht2 with ⟨wt2, ut2, hut2, ht2Eq⟩
    have hwt2 : w = wt2 := SmtSort.bv.inj (Sigma.mk.inj ht2Eq).1; subst hwt2
    have ht2V : t2 = Ops.Bv.bvneg ut2 := dynVal_bv_inj ht2Eq; subst ht2V
    rcases den_bv_bin (op := .bvudiv) rfl hut2 with ⟨wu2, nx2, yu2, hnx2, hyu2, hut2Eq⟩
    have hwu2 : w = wu2 := SmtSort.bv.inj (Sigma.mk.inj hut2Eq).1; subst hwu2
    have hut2V : ut2 = Ops.Bv.bvudiv nx2 yu2 := dynVal_bv_inj hut2Eq; subst hut2V
    have hyu2Eq : yu2 = y := den_var_bv_same hyu2 hy; subst yu2
    rcases den_bvneg hnx2 with ⟨wnx2, xx2, hxx2, hnx2Eq⟩
    rcases den_var_bv_eq hx hxx2 with ⟨rfl, rfl⟩
    have hnx2V : nx2 = Ops.Bv.bvneg x := dynVal_bv_inj hnx2Eq; subst hnx2V
    rcases den_ite he2 with ⟨c3, σ3, t3, e3, hc3, ht3, he3, he2Eq⟩
    have hσ3 : σ3 = .bv w := (Sigma.mk.inj he2Eq).1.symm; subst hσ3
    have he2V : e2 = Ops.Core.smtIte c3 t3 e3 := dynVal_bv_inj he2Eq; subst he2V
    rcases den_and2 hc3 with ⟨p3a, p3b, hp3a, hp3b, hc3Eq⟩
    have hp3a' : p3a = (x.msb = false) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_zero hwPos hx hn0 hp3a)).2; subst hp3a'
    have hp3b' : p3b = (y.msb = true) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_one hwPos hy hn0 hp3b)).2; subst hp3b'
    have hc3' : c3 = (x.msb = false ∧ y.msb = true) :=
      eq_of_heq (Sigma.mk.inj hc3Eq).2; subst hc3'
    rcases den_bvneg ht3 with ⟨wt3, ut3, hut3, ht3Eq⟩
    have hwt3 : w = wt3 := SmtSort.bv.inj (Sigma.mk.inj ht3Eq).1; subst hwt3
    have ht3V : t3 = Ops.Bv.bvneg ut3 := dynVal_bv_inj ht3Eq; subst ht3V
    rcases den_bv_bin (op := .bvudiv) rfl hut3 with ⟨wu3, xu3, ny3, hxu3, hny3, hut3Eq⟩
    have hwu3 : w = wu3 := SmtSort.bv.inj (Sigma.mk.inj hut3Eq).1; subst hwu3
    have hut3V : ut3 = Ops.Bv.bvudiv xu3 ny3 := dynVal_bv_inj hut3Eq; subst hut3V
    have hxu3Eq : xu3 = x := den_var_bv_same hxu3 hx; subst xu3
    rcases den_bvneg hny3 with ⟨wny3, yy3, hyy3, hny3Eq⟩
    rcases den_var_bv_eq hy hyy3 with ⟨rfl, rfl⟩
    have hny3V : ny3 = Ops.Bv.bvneg y := dynVal_bv_inj hny3Eq; subst hny3V
    rcases den_bv_bin (op := .bvudiv) rfl he3 with ⟨wu4, nx4, ny4, hnx4, hny4, he3Eq⟩
    have hwu4 : w = wu4 := SmtSort.bv.inj (Sigma.mk.inj he3Eq).1; subst hwu4
    have he3V : e3 = Ops.Bv.bvudiv nx4 ny4 := dynVal_bv_inj he3Eq; subst he3V
    rcases den_bvneg hnx4 with ⟨wnx4, xx4, hxx4, hnx4Eq⟩
    rcases den_var_bv_eq hx hxx4 with ⟨rfl, rfl⟩
    have hnx4V : nx4 = Ops.Bv.bvneg x := dynVal_bv_inj hnx4Eq; subst hnx4V
    rcases den_bvneg hny4 with ⟨wny4, yy4, hyy4, hny4Eq⟩
    rcases den_var_bv_eq hy hyy4 with ⟨rfl, rfl⟩
    have hny4V : ny4 = Ops.Bv.bvneg y := dynVal_bv_inj hny4Eq; subst hny4V
    exact dynVal_eq_of_bv_eq (bvsdiv_eq_ite_bvudiv x y)

rare_rewrite bv_srem_eliminate :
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
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_bin (op := .bvsrem) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR1⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_ite hR1 with ⟨c1, σ1, t1, e1, hc1, ht1, he1, rfl⟩
    rcases den_and2 hc1 with ⟨p1a, p1b, hp1a, hp1b, hc1Eq⟩
    have hp1a' : p1a = (x.msb = false) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_zero hwPos hx hn0 hp1a)).2; subst hp1a'
    have hp1b' : p1b = (y.msb = false) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_zero hwPos hy hn0 hp1b)).2; subst hp1b'
    have hc1' : c1 = (x.msb = false ∧ y.msb = false) :=
      eq_of_heq (Sigma.mk.inj hc1Eq).2; subst hc1'
    rcases den_bv_bin (op := .bvurem) rfl ht1 with ⟨wt1, xt1, yt1, hxt1, hyt1, ht1Eq⟩
    rcases den_var_bv_eq hx hxt1 with ⟨rfl, rfl⟩
    have hyt1Eq : yt1 = y := den_var_bv_same hyt1 hy; subst yt1
    have hσ1 : σ1 = .bv w := (Sigma.mk.inj ht1Eq).1; subst hσ1
    have ht1V : t1 = Ops.Bv.bvurem x y := dynVal_bv_inj ht1Eq; subst ht1V
    rcases den_ite he1 with ⟨c2, σ2, t2, e2, hc2, ht2, he2, he1Eq⟩
    have hσ2 : σ2 = .bv w := (Sigma.mk.inj he1Eq).1.symm; subst hσ2
    have he1V : e1 = Ops.Core.smtIte c2 t2 e2 := dynVal_bv_inj he1Eq; subst he1V
    rcases den_and2 hc2 with ⟨p2a, p2b, hp2a, hp2b, hc2Eq⟩
    have hp2a' : p2a = (x.msb = true) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_one hwPos hx hn0 hp2a)).2; subst hp2a'
    have hp2b' : p2b = (y.msb = false) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_zero hwPos hy hn0 hp2b)).2; subst hp2b'
    have hc2' : c2 = (x.msb = true ∧ y.msb = false) :=
      eq_of_heq (Sigma.mk.inj hc2Eq).2; subst hc2'
    rcases den_bvneg ht2 with ⟨wt2, ut2, hut2, ht2Eq⟩
    have hwt2 : w = wt2 := SmtSort.bv.inj (Sigma.mk.inj ht2Eq).1; subst hwt2
    have ht2V : t2 = Ops.Bv.bvneg ut2 := dynVal_bv_inj ht2Eq; subst ht2V
    rcases den_bv_bin (op := .bvurem) rfl hut2 with ⟨wu2, nx2, yu2, hnx2, hyu2, hut2Eq⟩
    have hwu2 : w = wu2 := SmtSort.bv.inj (Sigma.mk.inj hut2Eq).1; subst hwu2
    have hut2V : ut2 = Ops.Bv.bvurem nx2 yu2 := dynVal_bv_inj hut2Eq; subst hut2V
    have hyu2Eq : yu2 = y := den_var_bv_same hyu2 hy; subst yu2
    rcases den_bvneg hnx2 with ⟨wnx2, xx2, hxx2, hnx2Eq⟩
    rcases den_var_bv_eq hx hxx2 with ⟨rfl, rfl⟩
    have hnx2V : nx2 = Ops.Bv.bvneg x := dynVal_bv_inj hnx2Eq; subst hnx2V
    rcases den_ite he2 with ⟨c3, σ3, t3, e3, hc3, ht3, he3, he2Eq⟩
    have hσ3 : σ3 = .bv w := (Sigma.mk.inj he2Eq).1.symm; subst hσ3
    have he2V : e2 = Ops.Core.smtIte c3 t3 e3 := dynVal_bv_inj he2Eq; subst he2V
    rcases den_and2 hc3 with ⟨p3a, p3b, hp3a, hp3b, hc3Eq⟩
    have hp3a' : p3a = (x.msb = false) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_zero hwPos hx hn0 hp3a)).2; subst hp3a'
    have hp3b' : p3b = (y.msb = true) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_one hwPos hy hn0 hp3b)).2; subst hp3b'
    have hc3' : c3 = (x.msb = false ∧ y.msb = true) :=
      eq_of_heq (Sigma.mk.inj hc3Eq).2; subst hc3'
    rcases den_bv_bin (op := .bvurem) rfl ht3 with ⟨wu3, xu3, ny3, hxu3, hny3, ht3Eq⟩
    have hwu3 : w = wu3 := SmtSort.bv.inj (Sigma.mk.inj ht3Eq).1; subst hwu3
    have ht3V : t3 = Ops.Bv.bvurem xu3 ny3 := dynVal_bv_inj ht3Eq; subst ht3V
    have hxu3Eq : xu3 = x := den_var_bv_same hxu3 hx; subst xu3
    rcases den_bvneg hny3 with ⟨wny3, yy3, hyy3, hny3Eq⟩
    rcases den_var_bv_eq hy hyy3 with ⟨rfl, rfl⟩
    have hny3V : ny3 = Ops.Bv.bvneg y := dynVal_bv_inj hny3Eq; subst hny3V
    rcases den_bvneg he3 with ⟨we3, ue3, hue3, he3Eq⟩
    have hwe3 : w = we3 := SmtSort.bv.inj (Sigma.mk.inj he3Eq).1; subst hwe3
    have he3V : e3 = Ops.Bv.bvneg ue3 := dynVal_bv_inj he3Eq; subst he3V
    rcases den_bv_bin (op := .bvurem) rfl hue3 with ⟨wu4, nx4, ny4, hnx4, hny4, hue3Eq⟩
    have hwu4 : w = wu4 := SmtSort.bv.inj (Sigma.mk.inj hue3Eq).1; subst hwu4
    have hue3V : ue3 = Ops.Bv.bvurem nx4 ny4 := dynVal_bv_inj hue3Eq; subst hue3V
    rcases den_bvneg hnx4 with ⟨wnx4, xx4, hxx4, hnx4Eq⟩
    rcases den_var_bv_eq hx hxx4 with ⟨rfl, rfl⟩
    have hnx4V : nx4 = Ops.Bv.bvneg x := dynVal_bv_inj hnx4Eq; subst hnx4V
    rcases den_bvneg hny4 with ⟨wny4, yy4, hyy4, hny4Eq⟩
    rcases den_var_bv_eq hy hyy4 with ⟨rfl, rfl⟩
    have hny4V : ny4 = Ops.Bv.bvneg y := dynVal_bv_inj hny4Eq; subst hny4V
    exact dynVal_eq_of_bv_eq (bvsrem_eq_ite_bvurem x y)

rare_rewrite bv_smod_eliminate :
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
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_bin (op := .bvsmod) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR1⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    let uVal : BitVec w := Ops.Bv.bvurem
      (Ops.Core.smtIte (x.msb = true) (Ops.Bv.bvneg x) x)
      (Ops.Core.smtIte (y.msb = true) (Ops.Bv.bvneg y) y)
    have hDenU : ∀ {v}, PatDenotes tm si
        (pBvUrem
          (pIte (pEq (pBvExtract (pnumx (eSub (eReg 0) (eLit 1)))
            (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0)) (bvxVal (eLit 1) (eLit 1)))
            (pBvNeg (pvar 0)) (pvar 0))
          (pIte (pEq (pBvExtract (pnumx (eSub (eReg 0) (eLit 1)))
            (pnumx (eSub (eReg 0) (eLit 1))) (pvar 1)) (bvxVal (eLit 1) (eLit 1)))
            (pBvNeg (pvar 1)) (pvar 1))) v →
        v = ⟨.bv w, uVal⟩ := by
      intro v hv
      rcases den_bv_bin (op := .bvurem) rfl hv with ⟨wu, ax, ay, hax, hay, rfl⟩
      rcases den_ite hax with ⟨cx, σx, tx, ex, hcx, htx, hex, haxEq⟩
      have hcx' : cx = (x.msb = true) :=
        eq_of_heq (Sigma.mk.inj (den_msb_is_one hwPos hx hn0 hcx)).2; subst hcx'
      have hσx : σx = .bv w := (Sigma.mk.inj (den_var_eq hex hx)).1; subst hσx
      have hexV : ex = x := dynVal_bv_inj (den_var_eq hex hx); subst ex
      rcases den_bvneg htx with ⟨wtx, xx, hxx, htxEq⟩
      rcases den_var_bv_eq hx hxx with ⟨rfl, rfl⟩
      have htxV : tx = Ops.Bv.bvneg x := dynVal_bv_inj htxEq; subst tx
      have hwu : wu = w := SmtSort.bv.inj (Sigma.mk.inj haxEq).1; subst wu
      have haxV : ax = Ops.Core.smtIte (x.msb = true) (Ops.Bv.bvneg x) x :=
        dynVal_bv_inj haxEq; subst ax
      rcases den_ite hay with ⟨cy, σy, ty, ey, hcy, hty, hey, hayEq⟩
      have hcy' : cy = (y.msb = true) :=
        eq_of_heq (Sigma.mk.inj (den_msb_is_one hwPos hy hn0 hcy)).2; subst hcy'
      have hσy : σy = .bv w := (Sigma.mk.inj (den_var_eq hey hy)).1; subst hσy
      have heyV : ey = y := dynVal_bv_inj (den_var_eq hey hy); subst ey
      rcases den_bvneg hty with ⟨wty, yy, hyy, htyEq⟩
      rcases den_var_bv_eq hy hyy with ⟨rfl, rfl⟩
      have htyV : ty = Ops.Bv.bvneg y := dynVal_bv_inj htyEq; subst ty
      have hayV : ay = Ops.Core.smtIte (y.msb = true) (Ops.Bv.bvneg y) y :=
        dynVal_bv_inj hayEq; subst ay
      rfl
    rcases den_ite hR1 with ⟨c0, σ0, t0, e0, hc0, ht0, he0, rfl⟩
    have ht0' := hDenU ht0
    have hσ0 : σ0 = .bv w := (Sigma.mk.inj ht0').1; subst hσ0
    have ht0V : t0 = uVal := dynVal_bv_inj ht0'; subst ht0V
    rcases den_eq hc0 with ⟨σc0, uA, zA, huA, hzA, hc0Eq⟩
    have huA' := hDenU huA
    have hσc0 : σc0 = .bv w := (Sigma.mk.inj huA').1; subst hσc0
    have huAV : uA = uVal := dynVal_bv_inj huA'; subst huAV
    rcases den_bvx_zero hzA with ⟨wzA, _, _, hzAEq⟩
    have hwzA : w = wzA := SmtSort.bv.inj (Sigma.mk.inj hzAEq).1; subst hwzA
    have hzAV : zA = 0#w := dynVal_bv_inj hzAEq; subst hzAV
    have hc0' : c0 = (uVal = 0#w) := eq_of_heq (Sigma.mk.inj hc0Eq).2; subst hc0'
    rcases den_ite he0 with ⟨c1, σ1, t1, e1, hc1, ht1, he1, he0Eq⟩
    have hσ1 : σ1 = .bv w := (Sigma.mk.inj he0Eq).1.symm; subst hσ1
    have he0V : e0 = Ops.Core.smtIte c1 t1 e1 := dynVal_bv_inj he0Eq; subst he0V
    rcases den_and2 hc1 with ⟨p1a, p1b, hp1a, hp1b, hc1Eq⟩
    have hp1a' : p1a = (x.msb = false) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_zero hwPos hx hn0 hp1a)).2; subst hp1a'
    have hp1b' : p1b = (y.msb = false) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_zero hwPos hy hn0 hp1b)).2; subst hp1b'
    have hc1' : c1 = (x.msb = false ∧ y.msb = false) :=
      eq_of_heq (Sigma.mk.inj hc1Eq).2; subst hc1'
    have ht1V : t1 = uVal := dynVal_bv_inj (hDenU ht1); subst ht1V
    rcases den_ite he1 with ⟨c2, σ2, t2, e2, hc2, ht2, he2, he1Eq⟩
    have hσ2 : σ2 = .bv w := (Sigma.mk.inj he1Eq).1.symm; subst hσ2
    have he1V : e1 = Ops.Core.smtIte c2 t2 e2 := dynVal_bv_inj he1Eq; subst he1V
    rcases den_and2 hc2 with ⟨p2a, p2b, hp2a, hp2b, hc2Eq⟩
    have hp2a' : p2a = (x.msb = true) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_one hwPos hx hn0 hp2a)).2; subst hp2a'
    have hp2b' : p2b = (y.msb = false) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_zero hwPos hy hn0 hp2b)).2; subst hp2b'
    have hc2' : c2 = (x.msb = true ∧ y.msb = false) :=
      eq_of_heq (Sigma.mk.inj hc2Eq).2; subst hc2'
    rcases den_bv_nary2 (op := .bvadd) rfl ht2 with ⟨wt2, nu2, y2, hnu2, hy2, ht2Eq⟩
    have hwt2 : w = wt2 := SmtSort.bv.inj (Sigma.mk.inj ht2Eq).1; subst hwt2
    have ht2V : t2 = Ops.Bv.bvadd nu2 y2 := dynVal_bv_inj ht2Eq; subst ht2V
    have hy2Eq : y2 = y := den_var_bv_same hy2 hy; subst y2
    rcases den_bvneg hnu2 with ⟨wnu2, u2, hu2, hnu2Eq⟩
    have hwnu2 : w = wnu2 := SmtSort.bv.inj (Sigma.mk.inj hnu2Eq).1; subst hwnu2
    have hnu2V : nu2 = Ops.Bv.bvneg u2 := dynVal_bv_inj hnu2Eq; subst hnu2V
    have hu2V : u2 = uVal := dynVal_bv_inj (hDenU hu2); subst hu2V
    rcases den_ite he2 with ⟨c3, σ3, t3, e3, hc3, ht3, he3, he2Eq⟩
    have hσ3 : σ3 = .bv w := (Sigma.mk.inj he2Eq).1.symm; subst hσ3
    have he2V : e2 = Ops.Core.smtIte c3 t3 e3 := dynVal_bv_inj he2Eq; subst he2V
    rcases den_and2 hc3 with ⟨p3a, p3b, hp3a, hp3b, hc3Eq⟩
    have hp3a' : p3a = (x.msb = false) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_zero hwPos hx hn0 hp3a)).2; subst hp3a'
    have hp3b' : p3b = (y.msb = true) :=
      eq_of_heq (Sigma.mk.inj (den_msb_is_one hwPos hy hn0 hp3b)).2; subst hp3b'
    have hc3' : c3 = (x.msb = false ∧ y.msb = true) :=
      eq_of_heq (Sigma.mk.inj hc3Eq).2; subst hc3'
    rcases den_bv_nary2 (op := .bvadd) rfl ht3 with ⟨wt3, u3, y3, hu3, hy3, ht3Eq⟩
    have hwt3 : w = wt3 := SmtSort.bv.inj (Sigma.mk.inj ht3Eq).1; subst hwt3
    have ht3V : t3 = Ops.Bv.bvadd u3 y3 := dynVal_bv_inj ht3Eq; subst ht3V
    have hy3Eq : y3 = y := den_var_bv_same hy3 hy; subst y3
    have hu3V : u3 = uVal := dynVal_bv_inj (hDenU hu3); subst hu3V
    rcases den_bvneg he3 with ⟨we3, u4, hu4, he3Eq⟩
    have hwe3 : w = we3 := SmtSort.bv.inj (Sigma.mk.inj he3Eq).1; subst hwe3
    have he3V : e3 = Ops.Bv.bvneg u4 := dynVal_bv_inj he3Eq; subst he3V
    have hu4V : u4 = uVal := dynVal_bv_inj (hDenU hu4); subst hu4V
    exact dynVal_eq_of_bv_eq (bvsmod_eq_ite_bvurem x y)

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
