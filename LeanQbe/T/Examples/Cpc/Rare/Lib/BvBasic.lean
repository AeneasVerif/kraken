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
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack

@[expose] public section

/-! ## 1. `bvcomp` & Order Eliminations (21 Rules) -/

rare_rewrite bv_comp_eliminate :
  pBvComp (pvar 0) (pvar 1) ↦
    pIte (pEq (pvar 0) (pvar 1)) (bvxVal (eLit 1) (eLit 1)) (bvxVal (eLit 0) (eLit 1))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvcomp hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_ite hR with ⟨c, σ, vt, ve, hc, ht, he, rfl⟩
    have ht1 := den_bvx_val11 ht
    have hσ : σ = .bv 1 := (Sigma.mk.inj ht1).1; subst hσ
    have hvt : vt = 1#1 := dynVal_bv_inj ht1; subst hvt
    have hve : ve = 0#1 := dynVal_bv_inj (den_bvx_val01 he); subst hve
    rcases den_eq hc with ⟨σe, a, b, ha, hb, hcEq⟩
    have hσe : σe = .bv w := (Sigma.mk.inj (den_var_eq ha hx)).1; subst hσe
    have haEq : a = x := dynVal_bv_inj (den_var_eq ha hx); subst haEq
    have hbEq : b = y := dynVal_bv_inj (den_var_eq hb hy); subst hbEq
    have hcP : c = (a = b) := eq_of_heq (Sigma.mk.inj hcEq).2; subst hcP
    apply dynVal_eq_of_bv_eq
    unfold Ops.Bv.bvcomp Ops.Core.smtIte
    by_cases h : a = b
    · simp [h]
    · simp [h, beq_false_of_ne h]

rare_rewrite bv_commutative_comp :
  pBvComp (pvar 0) (pvar 1) ↦ pBvComp (pvar 1) (pvar 0)
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvcomp hL with ⟨w1, x1, y1, hx1, hy1, rfl⟩
    rcases den_bvcomp hR with ⟨w2, y2, x2, hy2, hx2, rfl⟩
    rcases den_var_bv_eq hx1 hx2 with ⟨rfl, rfl⟩
    have hyEq := den_var_bv_same hy1 hy2; subst hyEq
    apply dynVal_eq_of_bv_eq
    unfold Ops.Bv.bvcomp
    by_cases h : x1 = y1
    · simp [h]
    · have h' : y1 ≠ x1 := Ne.symm h
      simp [beq_false_of_ne h, beq_false_of_ne h']

rare_rewrite bv_comp_self :
  pBvComp (pvar 0) (pvar 0) ↦ bvxVal (eLit 1) (eLit 1)
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvcomp hL with ⟨w, x1, x2, hx1, hx2, rfl⟩
    have hxEq := den_var_bv_same hx1 hx2; subst hxEq
    rw [den_bvx_val11 hR]
    exact dynVal_eq_of_bv_eq (by simp [Ops.Bv.bvcomp])

rare_rewrite bv_sge_eliminate :
  pBvSge (pvar 0) (pvar 1) ↦ pBvSle (pvar 1) (pvar 0)
  by exact sound_bv_cmp_swap (op1 := .bvsge) (op2 := .bvsle) rfl rfl (fun _ _ => Iff.rfl)

rare_rewrite bv_sgt_eliminate :
  pBvSgt (pvar 0) (pvar 1) ↦ pBvSlt (pvar 1) (pvar 0)
  by exact sound_bv_cmp_swap (op1 := .bvsgt) (op2 := .bvslt) rfl rfl (fun _ _ => Iff.rfl)

rare_rewrite bv_uge_eliminate :
  pBvUge (pvar 0) (pvar 1) ↦ pBvUle (pvar 1) (pvar 0)
  by exact sound_bv_cmp_swap (op1 := .bvuge) (op2 := .bvule) rfl rfl (fun _ _ => Iff.rfl)

rare_rewrite bv_ugt_eliminate :
  pBvUgt (pvar 0) (pvar 1) ↦ pBvUlt (pvar 1) (pvar 0)
  by exact sound_bv_cmp_swap (op1 := .bvugt) (op2 := .bvult) rfl rfl (fun _ _ => Iff.rfl)

rare_rewrite bv_sle_eliminate :
  pBvSle (pvar 0) (pvar 1) ↦ pNot (pBvSlt (pvar 1) (pvar 0))
  by
    exact sound_bv_cmp_not_swap (op1 := .bvsle) (op2 := .bvslt) rfl rfl fun x y => by
      simp [bvCmpSem, Ops.Bv.bvsle_iff, Ops.Bv.bvslt_iff]

rare_rewrite bv_ule_eliminate :
  pBvUle (pvar 0) (pvar 1) ↦ pNot (pBvUlt (pvar 1) (pvar 0))
  by
    exact sound_bv_cmp_not_swap (op1 := .bvule) (op2 := .bvult) rfl rfl fun x y => by
      simp [bvCmpSem, Ops.Bv.bvule_iff, Ops.Bv.bvult_iff]

rare_rewrite bv_not_ult :
  pNot (pBvUlt (pvar 0) (pvar 1)) ↦ pBvUle (pvar 1) (pvar 0)
  by
    exact sound_not_bv_cmp_swap (op1 := .bvult) (op2 := .bvule) rfl rfl fun x y => by
      simp [bvCmpSem, Ops.Bv.bvult_iff, Ops.Bv.bvule_iff]

rare_rewrite bv_not_ule :
  pNot (pBvUle (pvar 0) (pvar 1)) ↦ pBvUlt (pvar 1) (pvar 0)
  by
    exact sound_not_bv_cmp_swap (op1 := .bvule) (op2 := .bvult) rfl rfl fun x y => by
      simp [bvCmpSem, Ops.Bv.bvult_iff, Ops.Bv.bvule_iff]

rare_rewrite bv_not_slt :
  pNot (pBvSlt (pvar 0) (pvar 1)) ↦ pBvSle (pvar 1) (pvar 0)
  by
    exact sound_not_bv_cmp_swap (op1 := .bvslt) (op2 := .bvsle) rfl rfl fun x y => by
      simp [bvCmpSem, Ops.Bv.bvslt_iff, Ops.Bv.bvsle_iff]

rare_rewrite bv_not_sle :
  pNot (pBvSle (pvar 0) (pvar 1)) ↦ pBvSlt (pvar 1) (pvar 0)
  by
    exact sound_not_bv_cmp_swap (op1 := .bvsle) (op2 := .bvslt) rfl rfl fun x y => by
      simp [bvCmpSem, Ops.Bv.bvslt_iff, Ops.Bv.bvsle_iff]

rare_rewrite bv_lt_self :
  pBvSlt (pvar 0) (pvar 0) ↦ pFalse
  by
    exact sound_bv_cmp_refl_false (op := .bvslt) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvslt_iff]

rare_rewrite bv_sle_self :
  pBvSle (pvar 0) (pvar 0) ↦ pTrue
  by
    exact sound_bv_cmp_refl_true (op := .bvsle) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvsle_iff]

rare_rewrite bv_sgt_self :
  pBvSgt (pvar 0) (pvar 0) ↦ pFalse
  by
    exact sound_bv_cmp_refl_false (op := .bvsgt) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvsgt_iff]

rare_rewrite bv_sge_self :
  pBvSge (pvar 0) (pvar 0) ↦ pTrue
  by
    exact sound_bv_cmp_refl_true (op := .bvsge) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvsge_iff]

rare_rewrite bv_ult_self :
  pBvUlt (pvar 0) (pvar 0) ↦ pFalse
  by
    exact sound_bv_cmp_refl_false (op := .bvult) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvult_iff]

rare_rewrite bv_ule_self :
  pBvUle (pvar 0) (pvar 0) ↦ pTrue
  by
    exact sound_bv_cmp_refl_true (op := .bvule) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvule_iff]

rare_rewrite bv_ugt_self :
  pBvUgt (pvar 0) (pvar 0) ↦ pFalse
  by
    exact sound_bv_cmp_refl_false (op := .bvugt) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvugt_iff]

rare_rewrite bv_uge_self :
  pBvUge (pvar 0) (pvar 0) ↦ pTrue
  by
    exact sound_bv_cmp_refl_true (op := .bvuge) rfl fun x => by
      simp [bvCmpSem, Ops.Bv.bvuge_iff]

/-! ## 2. Boundary Comparisons & `bvurem` Order (9 Rules) -/

rare_rewrite bv_ule_zero :
  pBvUle (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦
    pEq (pvar 0) (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvule) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨_, hz⟩
    rcases den_bvx_zero hz with ⟨w0, _, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hy0 : y = 0#w := dynVal_bv_inj hyEq; subst hy0
    rcases den_eq hR with ⟨σ, a, b, ha, hb, rfl⟩
    have hσ : σ = .bv w := (Sigma.mk.inj (den_var_eq ha hx)).1; subst hσ
    have haEq : a = x := dynVal_bv_inj (den_var_eq ha hx); subst haEq
    rcases den_bvx_zero hb with ⟨w2, _, _, hbEq⟩
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbEq).1; subst hw2
    have hb0 : b = 0#w := dynVal_bv_inj hbEq; subst hb0
    exact dynVal_eq_of_bool_iff (bvule_zero_iff a)

rare_rewrite bv_ult_one :
  pBvUlt (pvar 0) (withBvWidth 0 0 (bvxVal (eLit 1) (eReg 0))) ↦
    pEq (pvar 0) (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvult) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨_, hv⟩
    rcases den_bvx_val hv with ⟨w0, n, _, hwPos, he1, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hn : n = 1 := evalExpr_eLit_mp (by decide) he1; subst hn
    have hy1 : y = BitVec.ofNat w 1 := dynVal_bv_inj hyEq; subst hy1
    rcases den_eq hR with ⟨σ, a, b, ha, hb, rfl⟩
    have hσ : σ = .bv w := (Sigma.mk.inj (den_var_eq ha hx)).1; subst hσ
    have haEq : a = x := dynVal_bv_inj (den_var_eq ha hx); subst haEq
    rcases den_bvx_zero hb with ⟨w2, _, _, hbEq⟩
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbEq).1; subst hw2
    have hb0 : b = 0#w := dynVal_bv_inj hbEq; subst hb0
    exact dynVal_eq_of_bool_iff (bvult_one_iff hwPos a)

rare_rewrite bv_ult_zero_1 :
  pBvUlt (pbvlit 1 0) (pvar 0) ↦
    pNot (pEq (pvar 0) (bvxZero (eReg 0))) with [gLitZero 1, gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hgz : SemGuardHolds tm si (gLitZero 1) := hg _ (List.mem_cons_self ..)
    rcases den_bv_cmp (op := .bvult) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_bvlit hx with ⟨w1, z, _, _, _, _, hxEq, ht1, _⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hxEq).1; subst hw1
    have hxVal : x = BitVec.ofNat w z.toNat := dynVal_bv_inj hxEq; subst hxVal
    rcases hgz with ⟨dv1, w2, z2, ht1', hlit, hpred⟩
    have hdv := den_var_eq ht1' ht1
    have hz0 : z2 = 0 := by simpa [evalLitPred] using hpred
    subst hz0
    rcases hlit with ⟨_, h0⟩ | ⟨_, _, _, hbv⟩
    · rw [hdv] at h0; cases (Sigma.mk.inj h0).1
    · rw [hdv] at hbv
      have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbv).1; subst hw2
      have hbv0 : BitVec.ofNat w z.toNat = 0#w := dynVal_bv_inj hbv
      rcases den_not hR with ⟨P, hP, rfl⟩
      rcases den_eq hP with ⟨σ, a, b, ha, hb, hPEq⟩
      have hσ : σ = .bv w := (Sigma.mk.inj (den_var_eq ha hy)).1; subst hσ
      have haEq : a = y := dynVal_bv_inj (den_var_eq ha hy); subst haEq
      rcases den_bvx_zero hb with ⟨w3, _, _, hbEq⟩
      have hw3 : w = w3 := SmtSort.bv.inj (Sigma.mk.inj hbEq).1; subst hw3
      have hb0 : b = 0#w := dynVal_bv_inj hbEq; subst hb0
      have hP' : P = (a = 0#w) := eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
      rw [hbv0]
      exact dynVal_eq_of_bool_iff (bvult_zero_left_iff a)

rare_rewrite bv_ult_zero_2 :
  pBvUlt (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pFalse with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvult) rfl hL with ⟨w, x, y, _, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨_, hz⟩
    rcases den_bvx_zero hz with ⟨w0, _, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hy0 : y = 0#w := dynVal_bv_inj hyEq; subst hy0
    rw [den_false hR]
    exact dynVal_eq_of_bool_iff ⟨Ops.Bv.bvult_zero_false x, False.elim⟩

rare_rewrite bv_zero_ule :
  pBvUle (pbvlit 1 0) (pvar 0) ↦ pTrue with [gLitZero 1, gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hgz : SemGuardHolds tm si (gLitZero 1) := hg _ (List.mem_cons_self ..)
    rcases den_bv_cmp (op := .bvule) rfl hL with ⟨w, x, y, hx, _, rfl⟩
    rcases den_bvlit hx with ⟨w1, z, _, _, _, _, hxEq, ht1, _⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hxEq).1; subst hw1
    have hxVal : x = BitVec.ofNat w z.toNat := dynVal_bv_inj hxEq; subst hxVal
    rcases hgz with ⟨dv1, w2, z2, ht1', hlit, hpred⟩
    have hdv := den_var_eq ht1' ht1
    have hz0 : z2 = 0 := by simpa [evalLitPred] using hpred
    subst hz0
    rcases hlit with ⟨_, h0⟩ | ⟨_, _, _, hbv⟩
    · rw [hdv] at h0; cases (Sigma.mk.inj h0).1
    · rw [hdv] at hbv
      have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbv).1; subst hw2
      have hbv0 : BitVec.ofNat w z.toNat = 0#w := dynVal_bv_inj hbv
      rw [hbv0, den_true hR]
      exact dynVal_eq_of_bool_iff ⟨fun _ => trivial, fun _ => by simp [bvCmpSem, Ops.Bv.bvule_iff]⟩

rare_rewrite bv_ule_max :
  pBvUle (pvar 0) (withBvWidth 0 0 (bvxOnes (eReg 0))) ↦ pTrue with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvule) rfl hL with ⟨w, x, y, _, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨_, ho⟩
    rcases den_bvx_ones ho with ⟨w0, _, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hy1 : y = BitVec.allOnes w := dynVal_bv_inj hyEq; subst hy1
    rw [den_true hR]
    exact dynVal_eq_of_bool_iff ⟨fun _ => trivial, fun _ => by
      simp only [bvCmpSem, Ops.Bv.bvule_iff, BitVec.toNat_allOnes]; have := x.isLt; omega⟩

rare_rewrite bv_ult_ones :
  pBvUlt (pvar 0) (withBvWidth 0 0 (bvxOnes (eReg 0))) ↦
    pNot (pEq (pvar 0) (bvxOnes (eReg 0))) with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvult) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨_, ho⟩
    rcases den_bvx_ones ho with ⟨w0, _, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hy1 : y = BitVec.allOnes w := dynVal_bv_inj hyEq; subst hy1
    rcases den_not hR with ⟨P, hP, rfl⟩
    rcases den_eq hP with ⟨σ, a, b, ha, hb, hPEq⟩
    have hσ : σ = .bv w := (Sigma.mk.inj (den_var_eq ha hx)).1; subst hσ
    have haEq : a = x := dynVal_bv_inj (den_var_eq ha hx); subst haEq
    rcases den_bvx_ones hb with ⟨w2, _, _, hbEq⟩
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbEq).1; subst hw2
    have hb1 : b = BitVec.allOnes w := dynVal_bv_inj hbEq; subst hb1
    have hP' : P = (a = BitVec.allOnes w) := eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
    exact dynVal_eq_of_bool_iff (bvult_allOnes_iff a)

rare_rewrite bv_ult_add_one :
  pBvUlt (pvar 0) (pBvAdd2 (pvar 1) (withBvWidth 0 1 (bvxVal (eLit 1) (eReg 0)))) ↦
    pAnd2 (pNot (pEq (pvar 1) (bvxOnes (eReg 0)))) (pBvUle (pvar 0) (pvar 1)) with [gWidth 0 1]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvult) rfl hL with ⟨w, x, rhsL, hx, hrhsL, rfl⟩
    rcases den_bv_nary2 (op := .bvadd) rfl hrhsL with ⟨w1, y, o1, hy, ho1, hrEq⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hrEq).1; subst hw1
    have hrVal : rhsL = Ops.Bv.bvadd y o1 := dynVal_bv_inj hrEq; subst hrVal
    rcases den_withBvWidth ho1 with ⟨_, ho1'⟩
    rcases den_bvx_val ho1' with ⟨w2, n, _, hwPos, he1, _, ho1Eq⟩
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj ho1Eq).1; subst hw2
    have hn : n = 1 := evalExpr_eLit_mp (by decide) he1; subst hn
    have ho1Val : o1 = BitVec.ofNat w 1 := dynVal_bv_inj ho1Eq; subst ho1Val
    rcases den_and2 hR with ⟨P, Q, hP, hQ, rfl⟩
    rcases den_not hP with ⟨P0, hP0, hPEq⟩
    have hP' : P = ¬ P0 := eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
    rcases den_eq hP0 with ⟨σ, a, b, ha, hb, hP0Eq⟩
    have hσ : σ = .bv w := (Sigma.mk.inj (den_var_eq ha hy)).1; subst hσ
    have haEq : a = y := dynVal_bv_inj (den_var_eq ha hy); subst haEq
    rcases den_bvx_ones hb with ⟨w3, _, _, hbEq⟩
    have hw3 : w = w3 := SmtSort.bv.inj (Sigma.mk.inj hbEq).1; subst hw3
    have hb1 : b = BitVec.allOnes w := dynVal_bv_inj hbEq; subst hb1
    have hP0' : P0 = (a = BitVec.allOnes w) := eq_of_heq (Sigma.mk.inj hP0Eq).2; subst hP0'
    rcases den_bv_cmp (op := .bvule) rfl hQ with ⟨w4, x2, y2, hx2, hy2, hQEq⟩
    rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
    have hy2Eq : y2 = a := den_var_bv_same hy2 hy; subst hy2Eq
    have hQ' : Q = Ops.Bv.bvule x y2 := eq_of_heq (Sigma.mk.inj hQEq).2; subst hQ'
    exact dynVal_eq_of_bool_iff (bvult_add_one_iff hwPos x y2)

rare_rewrite bv_ugt_urem :
  pBvUgt (pBvUrem (pvar 0) (pvar 1)) (pvar 1) ↦
    withBvWidth 0 1 (pAnd2 (pEq (pvar 1) (bvxZero (eReg 0))) (pBvUgt (pvar 0) (bvxZero (eReg 0))))
    with [gWidth 0 1]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvugt) rfl hL with ⟨w, remV, y, hrem, hy, rfl⟩
    rcases den_bv_bin (op := .bvurem) rfl hrem with ⟨w1, x, y1, hx, hy1, hremEq⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hremEq).1; subst hw1
    have hremVal : remV = Ops.Bv.bvurem x y1 := dynVal_bv_inj hremEq; subst hremVal
    have hy1Eq : y1 = y := den_var_bv_same hy1 hy; subst hy1Eq
    rcases den_withBvWidth hR with ⟨_, hR'⟩
    rcases den_and2 hR' with ⟨P, Q, hP, hQ, rfl⟩
    rcases den_eq hP with ⟨σ, a, b, ha, hb, hPEq⟩
    have hσ : σ = .bv w := (Sigma.mk.inj (den_var_eq ha hy)).1; subst hσ
    have haEq : a = y1 := dynVal_bv_inj (den_var_eq ha hy); subst haEq
    rcases den_bvx_zero hb with ⟨w2, _, _, hbEq⟩
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbEq).1; subst hw2
    have hb0 : b = 0#w := dynVal_bv_inj hbEq; subst hb0
    have hP' : P = (a = 0#w) := eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
    rcases den_bv_cmp (op := .bvugt) rfl hQ with ⟨w3, x2, z3, hx2, hz3, hQEq⟩
    rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
    rcases den_bvx_zero hz3 with ⟨w4, _, _, hz3Eq⟩
    have hw4 : w = w4 := SmtSort.bv.inj (Sigma.mk.inj hz3Eq).1; subst hw4
    have hz30 : z3 = 0#w := dynVal_bv_inj hz3Eq; subst hz30
    have hQ' : Q = Ops.Bv.bvugt x (0#w) := eq_of_heq (Sigma.mk.inj hQEq).2; subst hQ'
    exact dynVal_eq_of_bool_iff (bvugt_bvurem_iff x a)

/-! ## 3. Complement & XOR Equality Solving (3 Rules) -/

rare_rewrite bv_not_neq :
  pEq (pvar 0) (pBvNot (pvar 0)) ↦ pFalse with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hgw : SemGuardHolds tm si (gWidth 0 0) := hg _ (List.mem_cons_self ..)
    rcases hgw with ⟨w0, x0, ht0, _, hwPos, _⟩
    rcases den_eq hL with ⟨σ, a, b, ha, hb, rfl⟩
    have hσ : σ = .bv w0 := (Sigma.mk.inj (den_var_eq ha ht0)).1; subst hσ
    have haEq : a = x0 := dynVal_bv_inj (den_var_eq ha ht0); subst haEq
    rcases den_bvnot hb with ⟨w1, x1, hx1, hbEq⟩
    have hw1 : w0 = w1 := SmtSort.bv.inj (Sigma.mk.inj hbEq).1; subst hw1
    have hbVal : b = Ops.Bv.bvnot x1 := dynVal_bv_inj hbEq; subst hbVal
    have hx1Eq : x1 = a := den_var_bv_same hx1 ha; subst hx1Eq
    rw [den_false hR]
    exact dynVal_eq_of_bool_iff ⟨bvnot_ne_self hwPos x1, False.elim⟩

rare_rewrite bv_eq_not_solve :
  pEq (pEq (pBvNot (pvar 0)) (pvar 1)) (pEq (pvar 0) (pBvNot (pvar 1))) ↦ pTrue
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_eq hL with ⟨σ, pL, pR, hpL, hpR, rfl⟩
    rcases den_eq hpL with ⟨σ1, a1, b1, ha1, hb1, hpLEq⟩
    have hσ : σ = .bool := (Sigma.mk.inj hpLEq).1; subst hσ
    have hpLVal : pL = (a1 = b1) := eq_of_heq (Sigma.mk.inj hpLEq).2; subst hpLVal
    rcases den_bvnot ha1 with ⟨w, x, hx, ha1Eq⟩
    have hσ1 : σ1 = .bv w := (Sigma.mk.inj ha1Eq).1; subst hσ1
    have ha1Val : a1 = Ops.Bv.bvnot x := dynVal_bv_inj ha1Eq; subst ha1Val
    rcases den_eq hpR with ⟨σ2, a2, b2, ha2, hb2, hpREq⟩
    have hpRVal : pR = (a2 = b2) := eq_of_heq (Sigma.mk.inj hpREq).2; subst hpRVal
    have hσ2 : σ2 = .bv w := (Sigma.mk.inj (den_var_eq ha2 hx)).1; subst hσ2
    have ha2Val : a2 = x := dynVal_bv_inj (den_var_eq ha2 hx); subst ha2Val
    rcases den_bvnot hb2 with ⟨w2, y2, hy2, hb2Eq⟩
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hb2Eq).1; subst hw2
    have hb2Val : b2 = Ops.Bv.bvnot y2 := dynVal_bv_inj hb2Eq; subst hb2Val
    have hyEq : y2 = b1 := den_var_bv_same hy2 hb1; subst hyEq
    rw [den_true hR]
    exact dynVal_eq_of_bool_iff ⟨fun _ => trivial, fun _ => propext (bv_eq_not_iff a2 y2)⟩

rare_rewrite bv_eq_xor_solve :
  pEq (pEq (pBvXor2 (pvar 0) (pvar 1)) (pvar 2)) (pEq (pvar 0) (pBvXor2 (pvar 2) (pvar 1))) ↦ pTrue
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_eq hL with ⟨σ, pL, pR, hpL, hpR, rfl⟩
    rcases den_eq hpL with ⟨σ1, a1, z1, ha1, hz1, hpLEq⟩
    have hσ : σ = .bool := (Sigma.mk.inj hpLEq).1; subst hσ
    have hpLVal : pL = (a1 = z1) := eq_of_heq (Sigma.mk.inj hpLEq).2; subst hpLVal
    rcases den_bv_nary2 (op := .bvxor) rfl ha1 with ⟨w, x, y, hx, hy, ha1Eq⟩
    have hσ1 : σ1 = .bv w := (Sigma.mk.inj ha1Eq).1; subst hσ1
    have ha1Val : a1 = Ops.Bv.bvxor x y := dynVal_bv_inj ha1Eq; subst ha1Val
    rcases den_eq hpR with ⟨σ2, a2, b2, ha2, hb2, hpREq⟩
    have hpRVal : pR = (a2 = b2) := eq_of_heq (Sigma.mk.inj hpREq).2; subst hpRVal
    have hσ2 : σ2 = .bv w := (Sigma.mk.inj (den_var_eq ha2 hx)).1; subst hσ2
    have ha2Val : a2 = x := dynVal_bv_inj (den_var_eq ha2 hx); subst ha2Val
    rcases den_bv_nary2 (op := .bvxor) rfl hb2 with ⟨w2, z2, y2, hz2, hy2, hb2Eq⟩
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hb2Eq).1; subst hw2
    have hb2Val : b2 = Ops.Bv.bvxor z2 y2 := dynVal_bv_inj hb2Eq; subst hb2Val
    have hzEq : z2 = z1 := den_var_bv_same hz2 hz1; subst hzEq
    have hyEq : y2 = y := den_var_bv_same hy2 hy; subst hyEq
    rw [den_true hR]
    exact dynVal_eq_of_bool_iff ⟨fun _ => trivial, fun _ => propext (bv_eq_xor_iff a2 y2 z2)⟩

/-! ## 4. 1-Bit `bvite` Simplifications & Branch Merging (12 Rules) -/

rare_rewrite bv_ite_equal_children :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1) (pvar 1) ↦ pvar 1
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_ite1 hL with ⟨c, σ, t, e, _, ht, he, rfl⟩
    have hte : t = e := eq_of_heq (Sigma.mk.inj (den_var_eq ht he)).2; subst hte
    rw [den_var_eq hR ht]
    exact congrArg (Sigma.mk σ) (Ops.Core.ite_same (c = 1#1) t)

rare_rewrite bv_ite_equal_cond_1 :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1) (pvar 2)) (pvar 3) ↦
    pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1) (pvar 3)
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_ite1 hL with ⟨c, σ, t, e2, hc, ht, he2, rfl⟩
    rcases den_ite1 ht with ⟨c', σ', t1, e1, hc', ht1, _, htEq⟩
    have hσ : σ = σ' := (Sigma.mk.inj htEq).1; subst hσ
    have htVal : t = Ops.Core.smtIte (c' = 1#1) t1 e1 := eq_of_heq (Sigma.mk.inj htEq).2
    subst htVal
    have hcEq : c' = c := den_var_bv_same hc' hc; subst hcEq
    rcases den_ite1 hR with ⟨c2, σ2, t1', e2', hc2, ht1', he2', rfl⟩
    have hc2Eq : c2 = c' := den_var_bv_same hc2 hc; subst hc2Eq
    have hσ2 : σ = σ2 := (Sigma.mk.inj (den_var_eq ht1 ht1')).1; subst hσ2
    have ht1Eq : t1 = t1' := eq_of_heq (Sigma.mk.inj (den_var_eq ht1 ht1')).2; subst ht1Eq
    have he2Eq : e2 = e2' := eq_of_heq (Sigma.mk.inj (den_var_eq he2 he2')).2; subst he2Eq
    apply congrArg (Sigma.mk σ)
    rcases bv1_cases c2 with rfl | rfl <;> simp [Ops.Core.smtIte]

rare_rewrite bv_ite_equal_cond_2 :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1)
    (pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)) ↦
    pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1) (pvar 3)
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_ite1 hL with ⟨c, σ, t1, e, hc, ht1, he, rfl⟩
    rcases den_ite1 he with ⟨c', σ', t2, e1, hc', _, he1, heEq⟩
    have hσ : σ = σ' := (Sigma.mk.inj heEq).1; subst hσ
    have heVal : e = Ops.Core.smtIte (c' = 1#1) t2 e1 := eq_of_heq (Sigma.mk.inj heEq).2
    subst heVal
    have hcEq : c' = c := den_var_bv_same hc' hc; subst hcEq
    rcases den_ite1 hR with ⟨c2, σ2, t1', e1', hc2, ht1', he1', rfl⟩
    have hc2Eq : c2 = c' := den_var_bv_same hc2 hc; subst hc2Eq
    have hσ2 : σ = σ2 := (Sigma.mk.inj (den_var_eq ht1 ht1')).1; subst hσ2
    have ht1Eq : t1 = t1' := eq_of_heq (Sigma.mk.inj (den_var_eq ht1 ht1')).2; subst ht1Eq
    have he1Eq : e1 = e1' := eq_of_heq (Sigma.mk.inj (den_var_eq he1 he1')).2; subst he1Eq
    apply congrArg (Sigma.mk σ)
    rcases bv1_cases c2 with rfl | rfl <;> simp [Ops.Core.smtIte]

rare_rewrite bv_ite_equal_cond_3 :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1) (pvar 2))
    (pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 3) (pvar 4)) ↦
    pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 1) (pvar 4)
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_ite1 hL with ⟨c, σ, t, e, hc, ht, he, rfl⟩
    rcases den_ite1 ht with ⟨ca, σa, t1, e1, hca, ht1, _, htEq⟩
    have hσa : σ = σa := (Sigma.mk.inj htEq).1; subst hσa
    have htVal : t = Ops.Core.smtIte (ca = 1#1) t1 e1 := eq_of_heq (Sigma.mk.inj htEq).2
    subst htVal
    have hcaEq : ca = c := den_var_bv_same hca hc; subst hcaEq
    rcases den_ite1 he with ⟨cb, σb, t2, e2, hcb, _, he2, heEq⟩
    have hσb : σ = σb := (Sigma.mk.inj heEq).1; subst hσb
    have heVal : e = Ops.Core.smtIte (cb = 1#1) t2 e2 := eq_of_heq (Sigma.mk.inj heEq).2
    subst heVal
    have hcbEq : cb = ca := den_var_bv_same hcb hc; subst hcbEq
    rcases den_ite1 hR with ⟨c2, σ2, t1', e2', hc2, ht1', he2', rfl⟩
    have hc2Eq : c2 = cb := den_var_bv_same hc2 hc; subst hc2Eq
    have hσ2 : σ = σ2 := (Sigma.mk.inj (den_var_eq ht1 ht1')).1; subst hσ2
    have ht1Eq : t1 = t1' := eq_of_heq (Sigma.mk.inj (den_var_eq ht1 ht1')).2; subst ht1Eq
    have he2Eq : e2 = e2' := eq_of_heq (Sigma.mk.inj (den_var_eq he2 he2')).2; subst he2Eq
    apply congrArg (Sigma.mk σ)
    rcases bv1_cases c2 with rfl | rfl <;> simp [Ops.Core.smtIte]

rare_rewrite bv_ite_merge_then_if :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (pIte (pEq (pvar 1) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)) (pvar 2) ↦
    pIte (pEq (pBvAnd2 (pvar 0) (pBvNot (pvar 1))) (bvxVal (eLit 1) (eLit 1))) (pvar 3) (pvar 2)
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_ite1 hL with ⟨c1, σ, t, t1b, hc1, ht, ht1b, rfl⟩
    rcases den_ite1 ht with ⟨c2, σa, t1, e1, hc2, ht1, he1, htEq⟩
    have hσa : σ = σa := (Sigma.mk.inj htEq).1; subst hσa
    have htVal : t = Ops.Core.smtIte (c2 = 1#1) t1 e1 := eq_of_heq (Sigma.mk.inj htEq).2
    subst htVal
    have ht1Eq : t1 = t1b := eq_of_heq (Sigma.mk.inj (den_var_eq ht1 ht1b)).2; subst ht1Eq
    rcases den_ite1 hR with ⟨cr, σr, e1', t1', hcr, he1', ht1', rfl⟩
    have hσr : σ = σr := (Sigma.mk.inj (den_var_eq ht1 ht1')).1; subst hσr
    have ht1'Eq : t1 = t1' := eq_of_heq (Sigma.mk.inj (den_var_eq ht1 ht1')).2; subst ht1'Eq
    have he1'Eq : e1 = e1' := eq_of_heq (Sigma.mk.inj (den_var_eq he1 he1')).2; subst he1'Eq
    rcases den_bv_nary2 (op := .bvand) rfl hcr with ⟨w, a1, nb2, ha1, hnb2, hcrEq⟩
    have hw : 1 = w := SmtSort.bv.inj (Sigma.mk.inj hcrEq).1; subst hw
    have hcrVal : cr = Ops.Bv.bvand a1 nb2 := dynVal_bv_inj hcrEq; subst hcrVal
    have ha1Eq : a1 = c1 := den_var_bv_same ha1 hc1; subst ha1Eq
    rcases den_bvnot hnb2 with ⟨w2, b2, hb2, hnb2Eq⟩
    have hw2 : 1 = w2 := SmtSort.bv.inj (Sigma.mk.inj hnb2Eq).1; subst hw2
    have hnb2Val : nb2 = Ops.Bv.bvnot b2 := dynVal_bv_inj hnb2Eq; subst hnb2Val
    have hb2Eq : b2 = c2 := den_var_bv_same hb2 hc2; subst hb2Eq
    apply congrArg (Sigma.mk σ)
    rcases bv1_cases a1 with rfl | rfl <;> rcases bv1_cases b2 with rfl | rfl <;>
      simp [Ops.Core.smtIte, Ops.Bv.bvand, Ops.Bv.bvnot]

rare_rewrite bv_ite_merge_else_if :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (pIte (pEq (pvar 1) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)) (pvar 3) ↦
    pIte (pEq (pBvAnd2 (pvar 0) (pvar 1)) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_ite1 hL with ⟨c1, σ, t, e1b, hc1, ht, he1b, rfl⟩
    rcases den_ite1 ht with ⟨c2, σa, t1, e1, hc2, ht1, he1, htEq⟩
    have hσa : σ = σa := (Sigma.mk.inj htEq).1; subst hσa
    have htVal : t = Ops.Core.smtIte (c2 = 1#1) t1 e1 := eq_of_heq (Sigma.mk.inj htEq).2
    subst htVal
    have he1Eq : e1 = e1b := eq_of_heq (Sigma.mk.inj (den_var_eq he1 he1b)).2; subst he1Eq
    rcases den_ite1 hR with ⟨cr, σr, t1', e1', hcr, ht1', he1', rfl⟩
    have hσr : σ = σr := (Sigma.mk.inj (den_var_eq ht1 ht1')).1; subst hσr
    have ht1'Eq : t1 = t1' := eq_of_heq (Sigma.mk.inj (den_var_eq ht1 ht1')).2; subst ht1'Eq
    have he1'Eq : e1 = e1' := eq_of_heq (Sigma.mk.inj (den_var_eq he1 he1')).2; subst he1'Eq
    rcases den_bv_nary2 (op := .bvand) rfl hcr with ⟨w, a1, b2, ha1, hb2, hcrEq⟩
    have hw : 1 = w := SmtSort.bv.inj (Sigma.mk.inj hcrEq).1; subst hw
    have hcrVal : cr = Ops.Bv.bvand a1 b2 := dynVal_bv_inj hcrEq; subst hcrVal
    have ha1Eq : a1 = c1 := den_var_bv_same ha1 hc1; subst ha1Eq
    have hb2Eq : b2 = c2 := den_var_bv_same hb2 hc2; subst hb2Eq
    apply congrArg (Sigma.mk σ)
    rcases bv1_cases a1 with rfl | rfl <;> rcases bv1_cases b2 with rfl | rfl <;>
      simp [Ops.Core.smtIte, Ops.Bv.bvand]

rare_rewrite bv_ite_merge_then_else :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 2)
    (pIte (pEq (pvar 1) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)) ↦
    pIte (pEq (pBvAnd2 (pBvNot (pvar 0)) (pBvNot (pvar 1))) (bvxVal (eLit 1) (eLit 1)))
      (pvar 3) (pvar 2)
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_ite1 hL with ⟨c1, σ, t1b, e, hc1, ht1b, he, rfl⟩
    rcases den_ite1 he with ⟨c2, σa, t1, e1, hc2, ht1, he1, heEq⟩
    have hσa : σ = σa := (Sigma.mk.inj heEq).1; subst hσa
    have heVal : e = Ops.Core.smtIte (c2 = 1#1) t1 e1 := eq_of_heq (Sigma.mk.inj heEq).2
    subst heVal
    have ht1Eq : t1 = t1b := eq_of_heq (Sigma.mk.inj (den_var_eq ht1 ht1b)).2; subst ht1Eq
    rcases den_ite1 hR with ⟨cr, σr, e1', t1', hcr, he1', ht1', rfl⟩
    have hσr : σ = σr := (Sigma.mk.inj (den_var_eq ht1 ht1')).1; subst hσr
    have ht1'Eq : t1 = t1' := eq_of_heq (Sigma.mk.inj (den_var_eq ht1 ht1')).2; subst ht1'Eq
    have he1'Eq : e1 = e1' := eq_of_heq (Sigma.mk.inj (den_var_eq he1 he1')).2; subst he1'Eq
    rcases den_bv_nary2 (op := .bvand) rfl hcr with ⟨w, na1, nb2, hna1, hnb2, hcrEq⟩
    have hw : 1 = w := SmtSort.bv.inj (Sigma.mk.inj hcrEq).1; subst hw
    have hcrVal : cr = Ops.Bv.bvand na1 nb2 := dynVal_bv_inj hcrEq; subst hcrVal
    rcases den_bvnot hna1 with ⟨w1, a1, ha1, hna1Eq⟩
    have hw1 : 1 = w1 := SmtSort.bv.inj (Sigma.mk.inj hna1Eq).1; subst hw1
    have hna1Val : na1 = Ops.Bv.bvnot a1 := dynVal_bv_inj hna1Eq; subst hna1Val
    have ha1Eq : a1 = c1 := den_var_bv_same ha1 hc1; subst ha1Eq
    rcases den_bvnot hnb2 with ⟨w2, b2, hb2, hnb2Eq⟩
    have hw2 : 1 = w2 := SmtSort.bv.inj (Sigma.mk.inj hnb2Eq).1; subst hw2
    have hnb2Val : nb2 = Ops.Bv.bvnot b2 := dynVal_bv_inj hnb2Eq; subst hnb2Val
    have hb2Eq : b2 = c2 := den_var_bv_same hb2 hc2; subst hb2Eq
    apply congrArg (Sigma.mk σ)
    rcases bv1_cases a1 with rfl | rfl <;> rcases bv1_cases b2 with rfl | rfl <;>
      simp [Ops.Core.smtIte, Ops.Bv.bvand, Ops.Bv.bvnot]

rare_rewrite bv_ite_merge_else_else :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1))) (pvar 3)
    (pIte (pEq (pvar 1) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)) ↦
    pIte (pEq (pBvAnd2 (pBvNot (pvar 0)) (pvar 1)) (bvxVal (eLit 1) (eLit 1))) (pvar 2) (pvar 3)
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_ite1 hL with ⟨c1, σ, e1b, e, hc1, he1b, he, rfl⟩
    rcases den_ite1 he with ⟨c2, σa, t1, e1, hc2, ht1, he1, heEq⟩
    have hσa : σ = σa := (Sigma.mk.inj heEq).1; subst hσa
    have heVal : e = Ops.Core.smtIte (c2 = 1#1) t1 e1 := eq_of_heq (Sigma.mk.inj heEq).2
    subst heVal
    have he1Eq : e1 = e1b := eq_of_heq (Sigma.mk.inj (den_var_eq he1 he1b)).2; subst he1Eq
    rcases den_ite1 hR with ⟨cr, σr, t1', e1', hcr, ht1', he1', rfl⟩
    have hσr : σ = σr := (Sigma.mk.inj (den_var_eq ht1 ht1')).1; subst hσr
    have ht1'Eq : t1 = t1' := eq_of_heq (Sigma.mk.inj (den_var_eq ht1 ht1')).2; subst ht1'Eq
    have he1'Eq : e1 = e1' := eq_of_heq (Sigma.mk.inj (den_var_eq he1 he1')).2; subst he1'Eq
    rcases den_bv_nary2 (op := .bvand) rfl hcr with ⟨w, na1, b2, hna1, hb2, hcrEq⟩
    have hw : 1 = w := SmtSort.bv.inj (Sigma.mk.inj hcrEq).1; subst hw
    have hcrVal : cr = Ops.Bv.bvand na1 b2 := dynVal_bv_inj hcrEq; subst hcrVal
    rcases den_bvnot hna1 with ⟨w1, a1, ha1, hna1Eq⟩
    have hw1 : 1 = w1 := SmtSort.bv.inj (Sigma.mk.inj hna1Eq).1; subst hw1
    have hna1Val : na1 = Ops.Bv.bvnot a1 := dynVal_bv_inj hna1Eq; subst hna1Val
    have ha1Eq : a1 = c1 := den_var_bv_same ha1 hc1; subst ha1Eq
    have hb2Eq : b2 = c2 := den_var_bv_same hb2 hc2; subst hb2Eq
    apply congrArg (Sigma.mk σ)
    rcases bv1_cases a1 with rfl | rfl <;> rcases bv1_cases b2 with rfl | rfl <;>
      simp [Ops.Core.smtIte, Ops.Bv.bvand, Ops.Bv.bvnot]

rare_rewrite bv_ite_const_children_1 :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (bvxVal (eLit 0) (eLit 1)) (bvxVal (eLit 1) (eLit 1)) ↦ pBvNot (pvar 0)
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_ite1 hL with ⟨c, σ, t, e, hc, ht, he, rfl⟩
    have ht0 := den_bvx_val01 ht
    have hσ : σ = .bv 1 := (Sigma.mk.inj ht0).1; subst hσ
    have htv : t = 0#1 := dynVal_bv_inj ht0; subst htv
    have hev : e = 1#1 := dynVal_bv_inj (den_bvx_val11 he); subst hev
    rcases den_bvnot hR with ⟨w, c2, hc2, rfl⟩
    rcases den_var_bv_eq hc hc2 with ⟨rfl, rfl⟩
    apply dynVal_eq_of_bv_eq
    rcases bv1_cases c with rfl | rfl <;> simp [Ops.Core.smtIte, Ops.Bv.bvnot]

rare_rewrite bv_ite_const_children_2 :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (bvxVal (eLit 1) (eLit 1)) (bvxVal (eLit 0) (eLit 1)) ↦ pvar 0
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_ite1 hL with ⟨c, σ, t, e, hc, ht, he, rfl⟩
    have ht1 := den_bvx_val11 ht
    have hσ : σ = .bv 1 := (Sigma.mk.inj ht1).1; subst hσ
    have htv : t = 1#1 := dynVal_bv_inj ht1; subst htv
    have hev : e = 0#1 := dynVal_bv_inj (den_bvx_val01 he); subst hev
    rw [den_var_eq hR hc]
    apply dynVal_eq_of_bv_eq
    rcases bv1_cases c with rfl | rfl <;> simp [Ops.Core.smtIte]

rare_rewrite bv_ite_width_one :
  pIte (pEq (pvar 0) (bvxVal (eLit 1) (eLit 1)))
    (bvxVal (eLit 1) (eLit 1)) (bvxVal (eLit 0) (eLit 1)) ↦ pvar 0
  by exact bv_ite_const_children_2.sound

rare_rewrite bv_ite_width_one_not :
  pIte (pEq (pvar 0) (bvxVal (eLit 0) (eLit 1)))
    (bvxVal (eLit 1) (eLit 1)) (bvxVal (eLit 0) (eLit 1)) ↦ pBvNot (pvar 0)
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_ite0 hL with ⟨c, σ, t, e, hc, ht, he, rfl⟩
    have ht1 := den_bvx_val11 ht
    have hσ : σ = .bv 1 := (Sigma.mk.inj ht1).1; subst hσ
    have htv : t = 1#1 := dynVal_bv_inj ht1; subst htv
    have hev : e = 0#1 := dynVal_bv_inj (den_bvx_val01 he); subst hev
    rcases den_bvnot hR with ⟨w, c2, hc2, rfl⟩
    rcases den_var_bv_eq hc hc2 with ⟨rfl, rfl⟩
    apply dynVal_eq_of_bv_eq
    rcases bv1_cases c with rfl | rfl <;> simp [Ops.Core.smtIte, Ops.Bv.bvnot]

/-! ## 5. `ArithBvConv` Conversions (`uf_*`, 6 Rules) -/

rare_rewrite uf_bv2nat_int2bv :
  pIntToBv (pnum 1) (pUbvToInt (pvar 0)) ↦ pvar 0
    with [gNumv 1 1, gWidth 0 0, gNumEq (eReg 1) (eReg 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgn : SemGuardHolds tm si (gNumv 1 1) := hg _ (List.mem_cons_self ..)
    have hgw : SemGuardHolds tm si (gWidth 0 0) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hge : SemGuardHolds tm si (gNumEq (eReg 1) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_intToBv hL with ⟨w, n, hwP, hnP, rfl⟩
    rcases den_num hwP with ⟨z, hzEq, ht1⟩
    have hz : Int.ofNat w = z := eq_of_heq (Sigma.mk.inj hzEq).2; subst hz
    rcases den_ubvToInt hnP with ⟨wx, x, hx, hnEq⟩
    have hn : n = Ops.Bv.ubvToInt x := eq_of_heq (Sigma.mk.inj hnEq).2; subst hn
    rcases hgn with ⟨dv1, n1, ht1', hn1, _, hsem⟩
    have hdv1 := den_var_eq ht1' ht1
    rcases hsem with hInt | ⟨_, _, _, hBv⟩
    · rw [hdv1] at hInt
      have hw1 : w = n1 := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hInt).2); subst hw1
      rcases hgw with ⟨wx', x', hx', hn0, _, _⟩
      rcases den_var_bv_eq hx hx' with ⟨rfl, rfl⟩
      rcases hge with ⟨v1, v2, he1, he2, hrel⟩
      have hv1 : v1 = w := den_num_eq (evalExpr_eReg_mp he1).2.1 hn1; subst hv1
      have hv2 : v2 = wx := den_num_eq (evalExpr_eReg_mp he2).2.1 hn0; subst hv2
      have hweq : v1 = v2 := beq_iff_eq.mp hrel; subst hweq
      rw [den_var_eq hR hx]
      exact dynVal_eq_of_bv_eq (Ops.Bv.intToBv_ubvToInt x)
    · rw [hdv1] at hBv; cases (Sigma.mk.inj hBv).1

rare_rewrite uf_bv2nat_int2bv_extend :
  pIntToBv (pnum 1) (pUbvToInt (pvar 0)) ↦
    withNumv 1 1 (withBvWidth 0 0 (pBvConcat (bvxZero (eSub (eReg 1) (eReg 0))) (pvar 0)))
    with [gNumLt (eReg 0) (eReg 1)]
  by
    intro tm si hg _ vL vR hL hR _
    have hltG : SemGuardHolds tm si (gNumLt (eReg 0) (eReg 1)) := hg _ (List.mem_cons_self ..)
    rcases den_intToBv hL with ⟨w, n, hwP, hnP, rfl⟩
    rcases den_num hwP with ⟨z, hzEq, ht1⟩
    have hz : Int.ofNat w = z := eq_of_heq (Sigma.mk.inj hzEq).2; subst hz
    rcases den_ubvToInt hnP with ⟨wx, x, hx, hnEq⟩
    have hn : n = Ops.Bv.ubvToInt x := eq_of_heq (Sigma.mk.inj hnEq).2; subst hn
    rcases den_withNumv hR with ⟨⟨dv1, n1, ht1', hn1, _, hsem⟩, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨wx', x', hx', hn0, _, _⟩, hR2⟩
    have hdv1 := den_var_eq ht1' ht1
    rcases hsem with hInt | ⟨_, _, _, hBv⟩
    · rw [hdv1] at hInt
      have hw1 : w = n1 := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hInt).2); subst hw1
      rcases den_var_bv_eq hx hx' with ⟨rfl, rfl⟩
      rcases hltG with ⟨v0, v1, he0, he1, hrel⟩
      have hv0 : v0 = wx := den_num_eq (evalExpr_eReg_mp he0).2.1 hn0; subst hv0
      have hv1 : v1 = w := den_num_eq (evalExpr_eReg_mp he1).2.1 hn1; subst hv1
      have hwxLt : v0 < v1 := of_decide_eq_true hrel
      rcases den_bvconcat hR2 with ⟨wk, wx2, zk, x2, hzk, hx2, rfl⟩
      rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
      rcases den_bvx_zero hzk with ⟨wk', heSub, _, hzkEq⟩
      have hwk : wk = wk' := SmtSort.bv.inj (Sigma.mk.inj hzkEq).1; subst hwk
      have hzk0 : zk = 0#wk := dynVal_bv_inj hzkEq; subst hzk0
      rcases evalExpr_sub_mp (exprPreserves_pushr 1) (exprPreserves_pushr 0) heSub with
        ⟨sa, sb, hsa, hsb, _, rfl⟩
      have hsaEq : sa = v1 := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn1; subst hsaEq
      have hsbEq : sb = v0 := den_num_eq (evalExpr_eReg_mp hsb).2.1 hn0; subst hsbEq
      exact intToBv_ubvToInt_extend_dyn hwxLt x
    · rw [hdv1] at hBv; cases (Sigma.mk.inj hBv).1

rare_rewrite uf_bv2nat_int2bv_extract :
  pIntToBv (pnum 1) (pUbvToInt (pvar 0)) ↦
    withNumv 1 1 (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0))
    with [gWidth 0 0, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hposG : SemGuardHolds tm si (gNumLt (eLit 0) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases den_intToBv hL with ⟨w, n, hwP, hnP, rfl⟩
    rcases den_num hwP with ⟨z, hzEq, ht1⟩
    have hz : Int.ofNat w = z := eq_of_heq (Sigma.mk.inj hzEq).2; subst hz
    rcases den_ubvToInt hnP with ⟨wx, x, hx, hnEq⟩
    have hn : n = Ops.Bv.ubvToInt x := eq_of_heq (Sigma.mk.inj hnEq).2; subst hn
    rcases den_withNumv hR with ⟨⟨dv1, n1, ht1', hn1, _, hsem⟩, hR1⟩
    have hdv1 := den_var_eq ht1' ht1
    rcases hsem with hInt | ⟨_, _, _, hBv⟩
    · rw [hdv1] at hInt
      have hw1 : w = n1 := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hInt).2); subst hw1
      rcases hposG with ⟨v0, v1, he0, he1, hrel⟩
      have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst hv0
      have hv1 : v1 = w := den_num_eq (evalExpr_eReg_mp he1).2.1 hn1; subst hv1
      have hwPos : 0 < v1 := of_decide_eq_true hrel
      rcases den_bvextract hR1 with ⟨hi, lo, wx2, x2, hhi, hlo, hx2, rfl⟩
      rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
      have hlo0 : lo = 0 :=
        Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hlo)).2)
      subst hlo0
      rcases den_numx hhi with ⟨hiN, heSub, hhiEq⟩
      have hhiN : hi = hiN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiEq).2); subst hhiN
      rcases evalExpr_sub_mp (exprPreserves_pushr 1) (exprPreserves_pushi _) heSub with
        ⟨sa, sb, hsa, hsb, _, rfl⟩
      have hsaEq : sa = v1 := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn1; subst hsaEq
      have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst hsbEq
      exact intToBv_ubvToInt_extract_dyn hwPos x
    · rw [hdv1] at hBv; cases (Sigma.mk.inj hBv).1

rare_rewrite uf_int2bv_bvult_equiv :
  pBvUlt (pvar 0) (pvar 1) ↦ pIntLt (pUbvToInt (pvar 0)) (pUbvToInt (pvar 1))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvult) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_int_cmp (op := .intLt) rfl hR with ⟨a, b, ha, hb, rfl⟩
    rcases den_ubvToInt ha with ⟨w1, x1, hx1, haEq⟩
    rcases den_var_bv_eq hx hx1 with ⟨rfl, rfl⟩
    have haVal : a = Ops.Bv.ubvToInt x := eq_of_heq (Sigma.mk.inj haEq).2; subst haVal
    rcases den_ubvToInt hb with ⟨w2, y2, hy2, hbEq⟩
    rcases den_var_bv_eq hy hy2 with ⟨rfl, rfl⟩
    have hbVal : b = Ops.Bv.ubvToInt y := eq_of_heq (Sigma.mk.inj hbEq).2; subst hbVal
    exact dynVal_eq_of_bool_iff (by simp [bvCmpSem, intCmpSem, Ops.Bv.bvult_iff,
      Ops.Ints.intLt, Ops.Bv.ubvToInt])

rare_rewrite uf_int2bv_bvule_equiv :
  pBvUle (pvar 0) (pvar 1) ↦ pIntLe (pUbvToInt (pvar 0)) (pUbvToInt (pvar 1))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_cmp (op := .bvule) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_int_cmp (op := .intLe) rfl hR with ⟨a, b, ha, hb, rfl⟩
    rcases den_ubvToInt ha with ⟨w1, x1, hx1, haEq⟩
    rcases den_var_bv_eq hx hx1 with ⟨rfl, rfl⟩
    have haVal : a = Ops.Bv.ubvToInt x := eq_of_heq (Sigma.mk.inj haEq).2; subst haVal
    rcases den_ubvToInt hb with ⟨w2, y2, hy2, hbEq⟩
    rcases den_var_bv_eq hy hy2 with ⟨rfl, rfl⟩
    have hbVal : b = Ops.Bv.ubvToInt y := eq_of_heq (Sigma.mk.inj hbEq).2; subst hbVal
    exact dynVal_eq_of_bool_iff (by simp [bvCmpSem, intCmpSem, Ops.Bv.bvule_iff,
      Ops.Ints.intLe, Ops.Bv.ubvToInt])

rare_rewrite uf_bv2nat_geq_elim :
  pIntGe (pUbvToInt (pvar 0)) (pnumx (eLit 0)) ↦ pTrue
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_int_cmp (op := .intGe) rfl hL with ⟨a, b, ha, hb, rfl⟩
    rcases den_ubvToInt ha with ⟨w, x, _, haEq⟩
    have haVal : a = Ops.Bv.ubvToInt x := eq_of_heq (Sigma.mk.inj haEq).2; subst haVal
    have hb0 : b = 0 := eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hb)).2; subst hb0
    rw [den_true hR]
    exact dynVal_eq_of_bool_iff ⟨fun _ => trivial, fun _ => Ops.Bv.ubvToInt_nonneg x⟩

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
